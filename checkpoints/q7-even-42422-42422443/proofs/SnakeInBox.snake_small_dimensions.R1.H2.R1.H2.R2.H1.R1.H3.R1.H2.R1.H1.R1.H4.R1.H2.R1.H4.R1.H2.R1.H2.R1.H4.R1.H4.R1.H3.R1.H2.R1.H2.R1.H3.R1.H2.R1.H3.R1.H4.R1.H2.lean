import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s41234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 9002857866071852417044) (lf 57349)) (node (lf 1319067) (lf 864785690750451728) (lf 1319067) (lf 1319067)) (node (lf 141300197728441) (lf 1135002771931398190) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255266891) (lf 1004413779926663224) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268778631) (lf 3490145) (lf 8117414162626811232298) (lf 10268778631)) (node (lf 90068884532266470469812234) (lf 702645111196188696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 14630469710) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461982863588) (lf 1099000918718709842) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570256915) (lf 1597456) (lf 7969903268128231079992) (lf 5570256915)) (node (lf 1466419) (lf 6862972507520915324956) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 909832137216704520) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315739) (lf 7453331357280361742344) (lf 16846315739) (lf 16846315739))) (node (node (lf 119307817394325) (lf 1116999922454822970) (lf 9002983996548232970314) (lf 119307817394325)) (node (lf 1116998273120780440) (lf 9297996777246626889772) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876579) (lf 1004400584578973734) (lf 876579) (lf 876579)) (node (lf 8658034801) (lf 7453331359479384997900) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3440955) (lf 8707908119275567382548) (lf 1597575)) (node (lf 2214830105) (lf 95665028186128) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 963870383332311094) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 972882535489667132) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 3244397) (lf 8707854088174666743850) (lf 11476770955)) (node (lf 3020251149) (lf 7084333434206809341976) (lf 3020251149) (lf 3020251149)) (node (lf 1941645) (lf 16643981408) (lf 1941645) (lf 1941645)) (node (lf 16577880279) (lf 1099005860212703327) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 107212585041944) (lf 9003056044246666379320) (lf 86321931657363)) (node (lf 7852236851) (lf 9150422815860589019164) (lf 7852236851) (lf 7852236851)) (node (lf 67626072694859) (lf 860280996711710732) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 8707836055084459556872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 917539) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 963864884700430380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 1044957720237375526) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 8707809035685718540300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 3162439) (lf 9002839861568947552294) (lf 1155205)) (node (lf 417827) (lf 102262098051088) (lf 417827) (lf 417827)) (node (lf 1630405) (lf 138550948364346) (lf 1630405) (lf 1630405)) (node (lf 16040943791) (lf 1004421477313478724) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9002857882564526833714) (lf 9887652997285959254020)) (node (lf 15906349229) (lf 7896071238244798824472) (lf 15906349229) (lf 15906349229)) (node (lf 12470404365078690807826) (lf 136347495825504) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643491687329514818043960) (lf 8117233999950018412552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893331) (lf 13087637548) (lf 8560235109484052758588) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 963856089681149980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067610) (lf 1044940126306500620) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345000124) (lf 8559955859918876213260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537050976269) (lf 136352529055840) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 819750797209681966) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 972882534281707562) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 9002758786880050085908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 9002983976757023670310) (lf 11208351879)) (node (lf 12282290311) (lf 981902372551442448) (lf 12282290311) (lf 12282290311)) (node (lf 1908953) (lf 136352327729216) (lf 1908953) (lf 1908953)) (node (lf 16846332147) (lf 1062958376529264710) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3473791) (lf 8117414170323392626744) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 9150566928849641881624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1004384089891045384) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360920) (lf 6936777487219280986120) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 8560262135479863541828) (lf 31337759285257)) (node (lf 66524816023607) (lf 9297942734051098345516) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1004410478975811604) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 6789203536828359393292) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 1116976278524854288) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 95665028448302) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13282196226605860044900) (lf 1004413779524010034) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548869) (lf 3326257) (lf 9002893894868871446548) (lf 548869)) (node (lf 1826977) (lf 981879282806915088) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 9150422830154240180278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 1004423675531460664) (lf 16846266603) (lf 16846266603))) (node (node (lf 1122437) (lf 3228003) (lf 7305793452179133595690) (lf 1122437)) (node (lf 102815948431499) (lf 6715389545532692463640) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663117) (lf 117654187327566) (lf 1663117) (lf 1663117)) (node (lf 138555110105316) (lf 1044957723592818776) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12013707411) (lf 13087146000) (lf 7969939296925250109496) (lf 12013707411)) (node (lf 133603213631667) (lf 783712103512260636) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297240) (lf 1004421473286946824) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846119099) (lf 8560136001704948105224) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428072601) (lf 639011) (lf 8560280160873489334360) (lf 119309428072601)) (node (lf 94902964506261946789871642) (lf 864785693971841068) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 1004406082137194534) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 8707709956493916209164) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 873778601320824964) (lf 3375425) (lf 7231889380094826070054) (lf 873778601320824964)) (node (lf 2214797329) (lf 864791188308672528) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 1135007169977909302) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314358828) (lf 1044940129527726140) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 3285391) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 59926403964941) (lf 783709905562746904) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611341) (lf 138555109113976) (lf 15906611341) (lf 15906611341)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 85772108734610) (lf 878301993364799516) (lf 8117450201319434911804) (lf 85772108734610)) (node (lf 7852204053) (lf 864776896805077020) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 1004403881369075724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 9003001974662858768392) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 16644595832) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 9298140892434703007788) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9002983962463372509196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3162443) (lf 7969840207837843128358) (lf 1105927)) (node (lf 15302230148) (lf 963875879145439248) (lf 15302230148) (lf 15302230148)) (node (lf 1777863) (lf 9298140900131284402234) (lf 1777863) (lf 1777863)) (node (lf 70926084186217) (lf 1044957722250641476) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11610988683) (lf 3219847) (lf 9002920932959310135346) (lf 11610988683)) (node (lf 1433647) (lf 9298023787849274884120) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 122605479125012) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 6789149491433807593480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159251) (lf 94564442988588) (lf 9002983988851651575868) (lf 12282159251)) (node (lf 100617327796375) (lf 1116978477548699676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067548) (lf 1098983321835044876) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056891) (lf 6789149493632830849036) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 1135043458626453624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 102266258800686) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 1044957720505810986) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 7969759133148945661972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 9003056034351061729318) (lf 13356032135)) (node (lf 1368201) (lf 119853210615824) (lf 1368201) (lf 1368201)) (node (lf 1044953874094915720) (lf 963875880890449984) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577880243) (lf 972888583004946506) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 107212852920336) (lf 7305793459875714990136) (lf 1140973581)) (node (lf 4362461201) (lf 1134990677303361560) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215052822) (lf 1004396184519131144) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 6936804508817045258248) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 8707854102468317904964) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 100067101294636) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695256) (lf 972882532805312532) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023663) (lf 6936804511016068513804) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 819740897712504848) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 1004423675128807474) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 8117396136133673811988) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 8560199058696801173524) (lf 286739)) (node (lf 1826971) (lf 1135001672419213328) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 9150449851752004452406) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1062972119954849848) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3211625) (lf 8707746001783609655338) (lf 5033271307)) (node (lf 129205167055019) (lf 7895981166252251250712) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611403) (lf 14362214486) (lf 15906611403) (lf 15906611403)) (node (lf 8121147479) (lf 1099000919121363032) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 878296495538143256) (lf 8117540271112959230008) (lf 14161436819)) (node (lf 133053390700723) (lf 100066027552796) (lf 133053390700723) (lf 133053390700723)) (node (lf 16711884953) (lf 1062954524547579912) (lf 16711884953) (lf 16711884953)) (node (lf 70926889558125) (lf 8560172030501967134728) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7969822190145161576596) (lf 138551552344142) (lf 9003074076237361938520) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 1116987273641574444) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 909832139229970470) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 8560172032700990390284) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8707664934791293583398) (lf 4630585349)) (node (lf 6509830161) (lf 100062001020944) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 864793389479493690) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1098983325056270396) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 3178869) (lf 8560118010396182773810) (lf 1155085)) (node (lf 59927477723149) (lf 100065759117336) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322848423038629232654) (lf 117655261151318) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926621122665) (lf 8117197971152999383048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 107212853477404) (lf 7969885255928744820796) (lf 1237015)) (node (lf 11363716799950966112276) (lf 10469621788) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675162) (lf 891817738975625228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 6124985642184786214924) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 117660831187030) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1116987273641852972) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 1004403883382341674) (lf 1908965) (lf 1908965)) (node (lf 3260681) (lf 8707908114877520871436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 9002857875967457067046) (lf 4764803079)) (node (lf 56628540137479) (lf 1135012667535654928) (lf 56628540137479) (lf 56628540137479)) (node (lf 14564253833) (lf 1135009369001164858) (lf 14564253833) (lf 14564253833)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 3416479) (lf 9003001997752602951730) (lf 11611119757)) (node (lf 96218744414351) (lf 119856968712216) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 122609103093823) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956283625) (lf 8707610875103090622472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 1116999921515298860) (lf 9003056046445689634876) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 860280997248581652) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 8707610877302113878028) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 819738698689216528) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 9150422825756193669166) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 1099000916034355242) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 6789203541226405904404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 7231952432688632627242) (lf 13745036271621)) (node (lf 1515657) (lf 138546787385360) (lf 1515657) (lf 1515657)) (node (lf 58829979607051) (lf 9298140903429819285568) (lf 58829979607051) (lf 58829979607051)) (node (lf 9224480056519836713138) (lf 1044957722653294666) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214731785) (lf 95662008287248) (lf 8560172056890246201400) (lf 2214731785)) (node (lf 7583834157) (lf 6715389547731715719196) (lf 7583834157) (lf 7583834157)) (node (lf 135804116066455) (lf 1004403881100640264) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 7748461248061741924360) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210760) (lf 1116999922186387510) (lf 9003074065242245660740) (lf 84628054252200188107210760)) (node (lf 136902151184567) (lf 819749697698054188) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450662432) (lf 1044957719029415956) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 7748461250260765179916) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939724) (lf 981870486713761808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 9150548926545760272430) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 1062972119552196658) (lf 1908965) (lf 1908965)) (node (lf 3309863) (lf 7231970434992514236436) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 8707836061681529323540) (lf 1204357)) (node (lf 1564815) (lf 11677319184) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 12214730806) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 1004410481660166204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033385995) (lf 3342697) (lf 8707809052178392956970) (lf 5033385995)) (node (lf 1053944578930204810) (lf 9150359763266782461976) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1941701) (lf 14630649946) (lf 1941701) (lf 1941701)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329107) (lf 10200834072) (lf 8560280143281303289912) (lf 1946329107)) (node (lf 4094107699) (lf 7084387479601361141788) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978131) (lf 860268902083624972) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 8707773004689676255240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 14630469667) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 11543511084) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 1004421475300212774) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 7305739406784581795878) (lf 9463472261)) (node (lf 12953329817) (lf 864793387331960848) (lf 12953329817) (lf 12953329817)) (node (lf 12027736550504384708614) (lf 119859250413626) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 909834889686761540) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 7969840214434912895026) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 102264782405656) (lf 103915460059277) (lf 103915460059277)) (node (lf 63228026216531) (lf 119854284406874) (lf 63228026216531) (lf 63228026216531)) (node (lf 66527500640313) (lf 6789068426640514777096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 878297596391964716) (lf 7969903270327254335548) (lf 5838675991)) (node (lf 31339772796967) (lf 10469769244) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1004418175020449804) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 7231790286609372577804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 119859854573658) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 7084369475098456277038) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 6936723450620822208532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 8707755006783841157158) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 786448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613961) (lf 117660629778496) (lf 1613961) (lf 1613961)) (node (lf 8255332435) (lf 1004421477447696454) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 3359103) (lf 7231970454783723536440) (lf 5301739535)) (node (lf 855780147877691534) (lf 138548666662936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 127558314950719) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 48929945346069) (lf 963877534318641198) (lf 8707773037675025088580) (lf 48929945346069)) (node (lf 4362543159) (lf 95669054717996) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 1004403881905946644) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 7231889365801174908940) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 963853888912556048) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 864786792409727022) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 1004406082942500914) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8560090972305744085012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188963496369373188) (lf 3375457) (lf 8707691958588081111082) (lf 1188963496369373188)) (node (lf 1400875) (lf 6346382606463792283672) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 1116998268758130752) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131109) (lf 1004421478253002834) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422724115) (lf 105557411520528) (lf 8117459206319666413624) (lf 3422724115)) (node (lf 1369155863667130412) (lf 774704905331245084) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 9076798002144061472918) (lf 882810539452432392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 8707691939896383438856) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507029) (lf 963877535123947578) (lf 9003056051943247773766) (lf 119307280507029)) (node (lf 12953526425) (lf 102266124582956) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 1134992876326060048) (lf 221207) (lf 221207)) (node (lf 4362575905) (lf 95665028595758) (lf 4362575905) (lf 4362575905)) (node (lf 8255283307) (lf 882810542673657912) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 7969840197942238478356) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 7453367392674450538516) (lf 90117)) (node (lf 1319063) (lf 94563234840592) (lf 1319063) (lf 1319063)) (node (lf 141300197728417) (lf 9298276001523035996206) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891))) (node (node (lf 1122439) (lf 3514795) (lf 8560136020396645777450) (lf 1122439)) (node (lf 102816082665643) (lf 702645112269930520) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663173) (lf 786510) (lf 1663173) (lf 1663173)) (node (lf 138555110105330) (lf 990910678095855704) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570453523) (lf 117660831105040) (lf 8117477220718175928376) (lf 5570453523)) (node (lf 3959873587) (lf 7084333436405832597532) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1004413776705437704) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315707) (lf 7748479262460251439112) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094446217) (lf 1135014320964337722) (lf 8707854105766852788298) (lf 101715094446217)) (node (lf 1531963) (lf 105564659515436) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 860288695038050342) (lf 942147) (lf 942147)) (node (lf 8658034785) (lf 7969840193544191967244) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3506491) (lf 9003056024455457079316) (lf 1204363)) (node (lf 2214830097) (lf 1116988373152940048) (lf 2214830097) (lf 2214830097)) (node (lf 178127595151426) (lf 100063075106870) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429734148749317144620) (lf 1004421476776607804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 3260781) (lf 9003001993354556440618) (lf 13624254603)) (node (lf 7315234859) (lf 95667712540696) (lf 7315234859) (lf 7315234859)) (node (lf 15906611397) (lf 16912449632) (lf 15906611397) (lf 15906611397)) (node (lf 16577880247) (lf 1099005867393450088) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 107212585173016) (lf 9003074058645175894072) (lf 86321931657349)) (node (lf 7852154901) (lf 9297996768450533867548) (lf 7852154901) (lf 7852154901)) (node (lf 50033349713947) (lf 1004396184787566604) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 9002983960264349253640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85232590957988797898440714) (lf 917571) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227823600260169882) (lf 9150548925446248644652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1062954526560845862) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8117540246923703418892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7231970444888118886438) (lf 1220741)) (node (lf 1417349) (lf 1116994970222805008) (lf 1417349) (lf 1417349)) (node (lf 14564253893) (lf 963872581281824826) (lf 14564253893) (lf 14564253893)) (node (lf 16040911023) (lf 990899682979577924) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 8560172053591711318066) (lf 9887652997286160605188)) (node (lf 15906218125) (lf 864774697781821464) (lf 15906218125) (lf 15906218125)) (node (lf 12470512451469747699730) (lf 138546787516512) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445145505848) (lf 8559955857719852957704) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893319) (lf 963877534184423468) (lf 8117540273311982485564) (lf 10268893319)) (node (lf 101717107957927) (lf 981870488190664732) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567305453124927516) (lf 1044957718492545036) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513899808129212) (lf 8707529812508821061644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 138551552344160) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 9150404811357684154414) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 1004421475568648234) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 6789167512429386874900) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8707854085975643488294) (lf 13355835527)) (node (lf 15503646887) (lf 117654187327504) (lf 15503646887) (lf 15503646887)) (node (lf 1777801) (lf 138551351017536) (lf 1777801) (lf 1777801)) (node (lf 16443662547) (lf 1062972120894373958) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3506559) (lf 8560136028093227171896) (lf 11745222791)) (node (lf 4362461229) (lf 9298140881439586730008) (lf 4362461229) (lf 4362461229)) (node (lf 47834326425623) (lf 860278797419986952) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 8560090965708674318344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945329673) (lf 878304194132918326) (lf 8707836088069808390212) (lf 48929945329673)) (node (lf 66524279136281) (lf 6863008545114027376684) (lf 66524279136281) (lf 66524279136281)) (node (lf 70925010313305) (lf 1004411578487455764) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056431) (lf 8560090967907697573900) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 1134990677302771728) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898615964) (lf 119858445107246) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1621357445551800420) (lf 972882534818578482) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408159) (lf 7305739396888977145876) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3375413) (lf 7453376399873705295892) (lf 90119)) (node (lf 1269911) (lf 94564442800144) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 1044940129259290680) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253513) (lf 3309923) (lf 7453367404769078444074) (lf 1253513)) (node (lf 129205167038635) (lf 7084324427007554584600) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832722117) (lf 119853210615886) (lf 14832722117) (lf 14832722117)) (node (lf 2023543) (lf 1062968272133914712) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 136352529055760) (lf 8117513249515194957880) (lf 14161191059)) (node (lf 133602945163411) (lf 783712104586002460) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885015) (lf 1004423672310235144) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 8707709954294892953608) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 1597518) (lf 8707854113463434182744) (lf 119309428007049)) (node (lf 94905178124558541550665770) (lf 9150449846254446313516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 882810541465698342) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 9002857861673805905932) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7969759143044550311974) (lf 1089541)) (node (lf 4362346521) (lf 12214255632) (lf 4362346521) (lf 4362346521)) (node (lf 1459221259480481796) (lf 9298276005921082507318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 1044957721713770556) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3441009) (lf 6936804531906789441586) (lf 13624369291)) (node (lf 4094009357) (lf 9150368770466037219352) (lf 4094009357) (lf 4094009357)) (node (lf 1062970471896088716) (lf 981902372954128470) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9150697582724241866934) (lf 6272523563778688778248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83572884127876) (lf 878304192388087836) (lf 8560172059089269456956) (lf 83572884127876)) (node (lf 7852236821) (lf 864776897878818844) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439179) (lf 1004406080392364044) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 8707908112678497615880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 16912449571) (lf 14698127515) (lf 14698127515)) (node (lf 4094124077) (lf 94565516967980) (lf 4094124077) (lf 4094124077)) (node (lf 7852564549) (lf 860285396771553322) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 8560280119092047478796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 8117414160427787976742) (lf 1006706695)) (node (lf 1368103) (lf 105559559241744) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 102262098362426) (lf 1908935) (lf 1908935)) (node (lf 7584194665) (lf 1062957277017636932) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049477) (lf 3244411) (lf 8560262125584258891826) (lf 95118293049477)) (node (lf 3154468903) (lf 10201186328) (lf 3154468903) (lf 3154468903)) (node (lf 133605092909203) (lf 122606687084582) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 6936723444023752441864) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 107213927219244) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 135801968418983) (lf 1134992876326617116) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1099000914021089292) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 6936723446222775697420) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 702645106632753168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 8043618181331607306286) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040927463) (lf 1062954526829281322) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 8560054943508725055508) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3178841) (lf 9003074048749571244070) (lf 7305658333200028598407)) (node (lf 1908903) (lf 1135026961187029008) (lf 1908903) (lf 1908903)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 1004421477716131914) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973577) (lf 94560953065488) (lf 7453367412465659838520) (lf 1140973577)) (node (lf 7583834159) (lf 1116976278525575192) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748167) (lf 860285394489851912) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 7231952413996934955016) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054144109948558278664) (lf 981891933365026870) (lf 9003002007648207601732) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 7896026213243641315372) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600517664) (lf 1004421474092253204) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023647) (lf 7231952416195958210572) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 837755296490422288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 1908967) (lf 1044940128856637490) (lf 1908967) (lf 1908967)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 8707773011286746021908) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 819750793317302288) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885804043) (lf 3228009) (lf 9002893906963499352106) (lf 2885804043)) (node (lf 837765199746654346) (lf 8043555118842196099096) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832722061) (lf 136353804124246) (lf 14832722061) (lf 14832722061)) (node (lf 8121147447) (lf 1044957723861254236) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 8560262128882793775160) (lf 7748434236364146507923)) (node (lf 133053122240658) (lf 819740901605031964) (lf 133053122240658) (lf 133053122240658)) (node (lf 136354006220952) (lf 1062972116733624328) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926889492573) (lf 8707745983091911983112) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7969822186296669536392) (lf 14362001443) (lf 9003056064037875679324) (lf 7969822186296669536392)) (node (lf 103916399648923) (lf 1135001672419491884) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1004413778718703654) (lf 1990887) (lf 1990887)) (node (lf 141304157634752) (lf 8707745985290935238668) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9002812839971183280166) (lf 1409392645)) (node (lf 6510092321) (lf 100063074762768) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 864793390553235514) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 1099000917242314812) (lf 16980484269) (lf 16980484269))) (node (node (lf 15944059559947) (lf 3228021) (lf 8707691962986127622194) (lf 15944059559947)) (node (lf 12684992683) (lf 8043600154838469885976) (lf 12684992683) (lf 12684992683)) (node (lf 12322920488879339945998) (lf 1117010363385905238) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306077785) (lf 8559919828922833928200) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 107212853608476) (lf 8117459208518689669180) (lf 1677910035)) (node (lf 1387172460663029780) (lf 963856087936253980) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 6272559594774731063308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 117660831318102) (lf 14698111115) (lf 14698111115)) (node (lf 4362575917) (lf 1135001672419770412) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 860290894329774122) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 9003056020057410568204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 7969876236634862157862) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 117653516173328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15637995657) (lf 9298276008120105762874) (lf 15637995657) (lf 15637995657)) (node (lf 7852679251) (lf 909835989198389318) (lf 7852679251) (lf 7852679251))) (node (node (lf 774704907278172292) (lf 3441021) (lf 8707908135768241799218) (lf 774704907278172292)) (node (lf 131403384971431) (lf 10201333784) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 122609640030271) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 6789167505832317108232) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7896026202252887867526) (lf 1135014320024813612) (lf 9003074060844199149628) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 1004396185324437524) (lf 138553297944732) (lf 138553297944732)) (node (lf 974943) (lf 9002758782482003574796) (lf 974943) (lf 974943))) (node (node (lf 86322065875085) (lf 837753097467133968) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 9297996778346138517550) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 6936777493816350752788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9739988966106397196292) (lf 3244381) (lf 7453313361573549899818) (lf 9739988966106397196292)) (node (lf 1908921) (lf 136347495825424) (lf 1908921) (lf 1908921)) (node (lf 12175328519692063694914) (lf 105560633245760) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 1062972121162809418) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 107214061027344) (lf 8707746009480191049784) (lf 10035172900632860393480)) (node (lf 7583670289) (lf 7084324429206577840156) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571270) (lf 846751500964691976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 7969822176946659196936) (lf 8255266907) (lf 8255266907))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 8117540278809540624454) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 9150404810258172526636) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 1062954525352886292) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 7969822179145682452492) (lf 1827007) (lf 1827007))) (node (node (lf 8117414155484147122316) (lf 85768349646864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 981880382721572910) (lf 1564847) (lf 1564847)) (node (lf 2040041) (lf 1099000916571226162) (lf 2040041) (lf 2040041)) (node (lf 3326247) (lf 7305757411287486660628) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 9002983966861419020308) (lf 1597573)) (node (lf 1826959) (lf 963865983540641808) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 136351656640566) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1004411581171810364) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3506539) (lf 8560262121186212380714) (lf 5033517067)) (node (lf 1053944579064422538) (lf 9297933715856727310360) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1613965) (lf 136354072559706) (lf 1613965) (lf 1613965)) (node (lf 16712130791) (lf 1062977068226936936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946361877) (lf 13087473688) (lf 8707854095871248138296) (lf 1946361877)) (node (lf 3825623061) (lf 102265050841116) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278171) (lf 1004384090159480844) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 8707809033486695284744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 11543642156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 990896932522786854) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 8560199054298754662412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 7969822193439333613606) (lf 10000343173)) (node (lf 105563922071704) (lf 12482723856) (lf 105563922071704) (lf 105563922071704)) (node (lf 15503909063) (lf 12483035194) (lf 15503909063) (lf 15503909063)) (node (lf 7584210991) (lf 1004413780731969604) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 8117414167024857743410) (lf 9887580933094851559428)) (node (lf 130304812884139) (lf 8043618169236979400728) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033618214931) (lf 1117012562409160794) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943320) (lf 6936642379230459625480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 878301994438541356) (lf 8560199080687033729084) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 10469900316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 972882532268441612) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 7305577262904345001996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025421) (lf 1117012567442522202) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 100067235512366) (lf 68723839311917) (lf 68723839311917)) (node (lf 2007269) (lf 891817740988891178) (lf 2007269) (lf 2007269)) (node (lf 3244301) (lf 7453232284685629177876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 8707773021182350671910) (lf 10134560903)) (node (lf 12282355879) (lf 917520) (lf 12282355879) (lf 12282355879)) (node (lf 15638143173) (lf 119859653066816) (lf 15638143173) (lf 15638143173)) (node (lf 8255332403) (lf 1004423676470984774) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 3383707) (lf 7305757431078695960632) (lf 5301723147)) (node (lf 1071961176664260774) (lf 963853890657894424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 860264503768612872) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 8707628889501600137224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759301641) (lf 107214061436974) (lf 7969939303522319876164) (lf 31337759301641)) (node (lf 3825655833) (lf 783720899605282860) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 860290892853379092) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 7969759128750899150860) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 981868287690473488) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787617948) (lf 864786793483468846) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 8707664924895688933396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188963496839159814) (lf 3408225) (lf 9002839863767970807850) (lf 1188963496839159814)) (node (lf 90067113590792198824411146) (lf 6420169582758764707864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 1135012667536048192) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250681444) (lf 1004423677276291154) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 105557613084688) (lf 8560181064089500958776) (lf 5570207763)) (node (lf 1369155862459154448) (lf 9150359765465805717532) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 9002839845076273135624) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007063) (lf 981891933633462330) (lf 9003074066341757288518) (lf 119309428007063)) (node (lf 16711688377) (lf 837764095133827116) (lf 16711688377) (lf 16711688377)) (node (lf 843843) (lf 860280998456541222) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 9002839847275296391180) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 783720896249823248) (lf 778267) (lf 778267)) (node (lf 8657575997) (lf 1116988373153349678) (lf 8657575997) (lf 8657575997)) (node (lf 7315742795) (lf 1004410481391730744) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 8117414150532183326740) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 8560172037099036901396) (lf 155653)) (node (lf 1319055) (lf 11543085072) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 102266795671606) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 109412288176133265261412394) (lf 972882535221231672) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268778629) (lf 3539297) (lf 8707709972986590625834) (lf 10268778629)) (node (lf 96218878664843) (lf 9297861658262689251352) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810635) (lf 917582) (lf 1810635) (lf 1810635)) (node (lf 136355885498596) (lf 1004423677678944344) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10134659219) (lf 119859854393360) (lf 8560199078488010473528) (lf 10134659219)) (node (lf 3691405331) (lf 95667980976156) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 1004418174752014344) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250203) (lf 7969840191345168711688) (lf 16846250203) (lf 16846250203))) (node (node (lf 119307280490633) (lf 13087801408) (lf 9003074068540780544074) (lf 119307280490633)) (node (lf 33539064487979) (lf 7896071249239915102252) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 1004403883113906214) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 8117414146134136815628) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3522875) (lf 9003074038853966594068) (lf 1597579)) (node (lf 4362346525) (lf 1135002771930857488) (lf 4362346525) (lf 4362346525)) (node (lf 178125514752004) (lf 1116992771199860790) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314407980) (lf 990896933999181884) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 3309933) (lf 8707908131370195288106) (lf 11476787339)) (node (lf 33538124898317) (lf 7895990173451506008088) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832672909) (lf 16643981424) (lf 14832672909) (lf 14832672909)) (node (lf 16577781975) (lf 1099008064269221996) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 1116999920173121560) (lf 7453367414664683094076) (lf 702645114753925252)) (node (lf 4094107669) (lf 105563585773596) (lf 4094107669) (lf 4094107669)) (node (lf 67626072694811) (lf 1004400582834143244) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 8560280116893024223240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1597552) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 981879283209945132) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1062972118746890278) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 8560262104693537964044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 7305757421183091310630) (lf 13221666949)) (node (lf 1876141) (lf 105558351282192) (lf 1876141) (lf 1876141)) (node (lf 15637995717) (lf 963872582355566650) (lf 15637995717) (lf 15637995717)) (node (lf 131407344877742) (lf 1004423676336767044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 3539321) (lf 8707746006181656166450) (lf 95118293049483)) (node (lf 130304812884109) (lf 864774698855563288) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512453668770955282) (lf 1135043453861691504) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955257345633878072) (lf 8707529810309797806088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282175639) (lf 981891932693938220) (lf 8560262131081817030716) (lf 12282175639)) (node (lf 101717107957911) (lf 9298140883638609985564) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861148) (lf 1062954524816015372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 9002677717688710758412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 136352529055856) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 9297978763947629002798) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 1004423674591936554) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 6936741465019331723284) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 9003001991155533185062) (lf 11208417415)) (node (lf 1035927981531652230) (lf 117655261069328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1908873) (lf 8043744292016778559552) (lf 1908873) (lf 1908873)) (node (lf 16443662515) (lf 1099000917913403462) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667109314694) (lf 3539327) (lf 8707709980683172020280) (lf 95667109314694)) (node (lf 3154485265) (lf 83570400690200) (lf 3154485265) (lf 3154485265)) (node (lf 103367511432038939215151174) (lf 1004393985495842824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812229816) (lf 8707664918298619166728) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48932092846101) (lf 107214598160438) (lf 9002983993249698086980) (lf 48932092846101)) (node (lf 4362543129) (lf 7084369473998944649260) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800609) (lf 1004413777510744084) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056415) (lf 8707664920497642422284) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 774704900767711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 11677728814) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 1004421476105519154) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 8707754996888236507156) (lf 155655)) (node (lf 1269903) (lf 94565516541968) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 7896071254737473241142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 1044957721445335096) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3342691) (lf 7969876238833885413418) (lf 1138699)) (node (lf 129204227498123) (lf 774702704026288152) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906463941) (lf 119861129461846) (lf 15906463941) (lf 15906463941)) (node (lf 8121147507) (lf 1062972122102333528) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 138551552344080) (lf 8560235107285029503032) (lf 12013723795)) (node (lf 133603213598867) (lf 9150368772665060474908) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384921) (lf 1044940126038065160) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 9002857859474782650376) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789122479188201341064) (lf 13087014990) (lf 8707908156658962727000) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 9298023798844391161900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1004410480183771174) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 7969876222341210996748) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8707628905994274553894) (lf 872488965)) (node (lf 6509830169) (lf 963870381587218448) (lf 6509830169) (lf 6509830169)) (node (lf 1876165) (lf 105565599039546) (lf 1876165) (lf 1876165)) (node (lf 15906726061) (lf 1062954528037240892) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 3457393) (lf 7969822200036403380274) (lf 13624500363)) (node (lf 7315365933) (lf 9297942723055982067736) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556295) (lf 981902374027870294) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 6789032397843495747592) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 13087506460) (lf 8707746011679214305340) (lf 85771907383428)) (node (lf 1387141674337452052) (lf 9150449837458353291292) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 9003056017858387312648) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 1116987273641721900) (lf 4094124061) (lf 4094124061)) (node (lf 15906709733) (lf 1004400584847409194) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8707854071681992327180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 8560136018197622521894) (lf 1543577607)) (node (lf 56628540203047) (lf 105560632983568) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630345) (lf 1135009369001033786) (lf 1630345) (lf 1630345)) (node (lf 8657969261) (lf 1062972120760156228) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537246853) (lf 3375485) (lf 9002983983354093436978) (lf 10537246853)) (node (lf 25841409253391) (lf 83570400542744) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 122607492390962) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456473) (lf 7969741112153366380552) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159239) (lf 94565516541987) (lf 8707854098070271393852) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1116978477548830748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 860278798225293332) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 7969741114352389636108) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 774702701744422928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 837765194645454894) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257831) (lf 1062972119015325738) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 8707628896098669903892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3277145) (lf 9002812842170206535722) (lf 1122313)) (node (lf 12416508041) (lf 7516979216) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 981890278326222912) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 94562496643088) (lf 7748515317645549535288) (lf 18143082815497)) (node (lf 7583686673) (lf 1134990677303492632) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415315) (lf 1004400582565707784) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 7305739390291907379208) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 107214598307894) (lf 8707908145663846449220) (lf 84628054252200188107210772)) (node (lf 12953526455) (lf 8043600165833586163756) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 1004423673115541524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 7305739392490930634764) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 864776894657298448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 963865984212058158) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 1044957721042681906) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 8707691946493453205524) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 9002920916466635718676) (lf 1106053)) (node (lf 1564823) (lf 837765192095219728) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 119858981978166) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033287691) (lf 3260777) (lf 7969885246033140170794) (lf 5033287691)) (node (lf 1053944579064430763) (lf 774702705234247704) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906463885) (lf 138552827412566) (lf 15906463885) (lf 15906463885)) (node (lf 7986798679) (lf 1062972122370768988) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 878304192119652376) (lf 8707836081472738623544) (lf 1220629)) (node (lf 133053390676114) (lf 9150404801462079504412) (lf 133053390676114) (lf 133053390676114)) (node (lf 1794139) (lf 1098983321566609416) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8707754990291166740488) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969822190145161576584) (lf 14362001475) (lf 9003074078436385194076) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 117659287601196) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 1004418176765280294) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9002893890470824935436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 6936804525309719674918) (lf 4630618117)) (node (lf 10805813401) (lf 1116992771199516688) (lf 10805813401) (lf 10805813401)) (node (lf 47834057990151) (lf 9150449853951027707962) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930598572) (lf 891820491177246788) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559941) (lf 3277173) (lf 9002839868166017318962) (lf 15944059559941)) (node (lf 11611234445) (lf 819738702581776408) (lf 11611234445) (lf 11611234445)) (node (lf 12322920488879339913230) (lf 1117010363386036310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077753) (lf 8707493781512778776584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 1116999920441557020) (lf 8560181066288524214332) (lf 1677910023)) (node (lf 1387172460931514388) (lf 117658213859356) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 6789068428839538032652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 4362575901) (lf 9298276000423524368428) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 1004406082405629994) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 9003074034455920082956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3440975) (lf 8707745999584586399782) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 14362001424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777861) (lf 12885540928) (lf 1777861) (lf 1777861)) (node (lf 7852679219) (lf 1004413780866187334) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 3506557) (lf 9003056040948131495986) (lf 1140973579)) (node (lf 131403384971407) (lf 10201464856) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970752647314) (lf 122610042732607) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 6936741458422261956616) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 878307492130979886) (lf 8117459212916736180292) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6862972516317008347180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 6789167508031340363788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 864774695634010128) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 105564793733166) (lf 139101174472877) (lf 139101174472877)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 7969795161945964691476) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 7969822195638356869162) (lf 9739988966106397196292)) (node (lf 1908873) (lf 138546787516432) (lf 1908873) (lf 1908873)) (node (lf 12175256455500754599946) (lf 1116998268757999680) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121131123) (lf 1099000918181838922) (lf 8121131123) (lf 8121131123))) (node (node (lf 1204243) (lf 107214597963792) (lf 9002893914660080746552) (lf 1204243)) (node (lf 7583834129) (lf 94568469331996) (lf 7583834129) (lf 7583834129)) (node (lf 8191327264458147414166) (lf 860290892048072712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 8117396129536604045320) (lf 8255135803) (lf 8255135803))) (node (node (lf 84122774184073) (lf 107214866595898) (lf 8560262136579375169606) (lf 84122774184073)) (node (lf 16711622839) (lf 9297978762848117375020) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 1062972117538930708) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 8117396131735627300876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 85769423388688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 981880383795314734) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 860290895269298232) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 7453331363877431509012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 8707854076080038838292) (lf 1138823)) (node (lf 8191210140627507527822) (lf 981880382318559248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 1004413780195098684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3178861) (lf 8707836073776157229098) (lf 9597722763)) (node (lf 1417261) (lf 6715398552731947221016) (lf 1417261) (lf 1417261)) (node (lf 1941725) (lf 138553095848026) (lf 1941725) (lf 1941725)) (node (lf 16712130775) (lf 1062977070374420584) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893637) (lf 963877532842246168) (lf 9003002001051137835064) (lf 1677893637)) (node (lf 7852204083) (lf 837755299040804892) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978123) (lf 860278797688422412) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 8117540244724680163336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 786467) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 1004423674323501094) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227907) (lf 8707773006888699510796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122437) (lf 3293509) (lf 8560118003799113007142) (lf 1122437)) (node (lf 319523) (lf 963872580610506768) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 12483166266) (lf 14430036103) (lf 14430036103)) (node (lf 7449960527) (lf 945863686705791044) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 8560136024794692288562) (lf 9887652990688889487364)) (node (lf 130303739125901) (lf 837753101091291160) (lf 130303739125901) (lf 130303739125901)) (node (lf 63228026183699) (lf 1135026961187078234) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950943288) (lf 7305577260705321746440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 878304193461829676) (lf 7969939299124273365052) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 136349911810076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 1004421473555382284) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 7969660049559096819724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521685) (lf 1135026965952036954) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311901) (lf 8043600166933097791534) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 1004413778987139114) (lf 1876165) (lf 1876165)) (node (lf 3260685) (lf 7969741118750436147220) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 8560262118987189125158) (lf 11208302727)) (node (lf 11745419399) (lf 16643981328) (lf 11745419399) (lf 11745419399)) (node (lf 14564237449) (lf 12885688384) (lf 14564237449) (lf 14564237449)) (node (lf 7718199347) (lf 1044943978019749958) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3408255) (lf 7748479288848530505784) (lf 5301723143)) (node (lf 1071961176664260750) (lf 981868288093667352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 1004379691844468744) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956185305) (lf 9002776794681489833992) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 48929945346057) (lf 107214061568046) (lf 8707809066472044118084) (lf 48929945346057)) (node (lf 8120639543) (lf 783720900679024684) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1004406080929234964) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 8560054939110678544396) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 83569326358544) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730668) (lf 9150449847353957941294) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 66528037642343) (lf 1004410480989077554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496839159812) (lf 3440993) (lf 7231970447087142141994) (lf 1188963496839159812)) (node (lf 90068884532267570048622626) (lf 85772107743256) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14698504331) (lf 9298276011418640646208) (lf 14698504331) (lf 14698504331)) (node (lf 139104933028083) (lf 1044957723190165586) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570224147) (lf 107215269134352) (lf 8707755016679445807160) (lf 5570224147)) (node (lf 1369155863667130384) (lf 9297933718055750565916) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1777753) (lf 891817738707189768) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 7231970428395444469768) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 107214866743354) (lf 8560262138778398425162) (lf 88520954912905)) (node (lf 136902151184537) (lf 837764096207568940) (lf 136902151184537) (lf 136902151184537)) (node (lf 843811) (lf 1004396186532397094) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 7231970430594467725324) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 819749693805658128) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 1135002771931267118) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 891817741928415288) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 8560136008302017871892) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 8707745989688981749780) (lf 286725)) (node (lf 1564833) (lf 963864884028997648) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 837769593765707830) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 1004421476508172344) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3162467) (lf 9002857878166480322602) (lf 10268778629)) (node (lf 129204361732267) (lf 6420241640352802766872) (lf 129204361732267) (lf 129204361732267)) (node (lf 1941707) (lf 16643981390) (lf 1941707) (lf 1941707)) (node (lf 138554908754148) (lf 1044953873624399960) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 13087014928) (lf 8707773031077955321912) (lf 10403094675)) (node (lf 102816619585683) (lf 8043564128240474112028) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510616) (lf 972882532000006152) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250171) (lf 8117414143935113560072) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007061) (lf 107215269527616) (lf 9003074072938827055186) (lf 119309428007061)) (node (lf 67623924949019) (lf 864785692898099244) (lf 67623924949019) (lf 67623924949019)) (node (lf 106994141370981130044981282) (lf 860290894061338662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 8560136003903971360780) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6936741474914936373286) (lf 1597587)) (node (lf 6509830173) (lf 837769590141796368) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 1116992771199991862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 1004423675799896124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624270987) (lf 3342701) (lf 9003056036550084984874) (lf 13624270987)) (node (lf 59927477723179) (lf 783709904489005080) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906414733) (lf 16912449648) (lf 15906414733) (lf 15906414733)) (node (lf 16577781943) (lf 1099008066416705644) (lf 16577781943) (lf 16577781943))) (node (node (lf 702645114753925252) (lf 1135014318682636312) (lf 7969876248729490063420) (lf 702645114753925252)) (node (lf 7852236857) (lf 7896071240443822080028) (lf 7852236857) (lf 7852236857)) (node (lf 67626072629275) (lf 860288693293219852) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 8707854069482969071624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 16643981347) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 9150566939844758159404) (lf 4362575931) (lf 4362575931)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 8707836057283482812428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3293511) (lf 7453331373773036159014) (lf 1613957)) (node (lf 1876101) (lf 12885426192) (lf 1876101) (lf 1876101)) (node (lf 13356277897) (lf 9150566947541339553850) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 1044942878508122180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246859) (lf 3187075) (lf 9002893911361545863218) (lf 10537246859)) (node (lf 1062952877763674252) (lf 9150449835259330035736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 122604942254092) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 9002677715489687502856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429659287) (lf 94564442800163) (lf 8707836083671761879100) (lf 14429659287)) (node (lf 135802102669491) (lf 85769423945756) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287716380) (lf 1062972117002059788) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872510601273245884) (lf 6272640659568023879692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569869) (lf 138551552344176) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 7084387489496965791790) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 1044940128319766570) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 7231889370199221420052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 8707908129171172032550) (lf 13355901063)) (node (lf 1515687) (lf 1117010363385823248) (lf 1515687) (lf 1515687)) (node (lf 15638143113) (lf 963875879816708160) (lf 15638143113) (lf 15638143113)) (node (lf 16577880275) (lf 1004418179181199434) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 107212584452112) (lf 9002857885863061717048) (lf 9346855575561)) (node (lf 7583686701) (lf 1116976278525444120) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215151126) (lf 860280996443275272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 9002812823478508863496) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48932092846089) (lf 13087719478) (lf 8560280149878373056580) (lf 48932092846089)) (node (lf 8120705081) (lf 819749695416352812) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313249) (lf 1004418175557320724) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056383) (lf 9002812825677532119052) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 783712100156669968) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 11677859886) (lf 516155) (lf 516155)) (node (lf 1621361844068098148) (lf 990896933328093234) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 7969822183543728963604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 9002902902068126203924) (lf 155659)) (node (lf 1564827) (lf 1116987273641295888) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 864791191529979958) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1062954527768805432) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3178857) (lf 8560172049193664806954) (lf 2885787659)) (node (lf 102816082649227) (lf 94568200896536) (lf 102816082649227) (lf 102816082649227)) (node (lf 13624713357) (lf 14362083414) (lf 13624713357) (lf 13624713357)) (node (lf 8121147495) (lf 1098997069152944216) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 878287699444989976) (lf 8707809059874974351416) (lf 12013756563)) (node (lf 102266796662930) (lf 9297942725255005323292) (lf 102266796662930) (lf 102266796662930)) (node (lf 136903762043033) (lf 1044957718224109576) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732019293) (lf 8117450172732132589576) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7969714099905612644488) (lf 136352529055822) (lf 9003056061838852423768) (lf 7969714099905612644488)) (node (lf 94905178124558541550600218) (lf 94564443078700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1004411579695415334) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 8117450174931155845132) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 6789203551122010554406) (lf 1409359877)) (node (lf 4362346513) (lf 981884780365135888) (lf 4362346513) (lf 4362346513)) (node (lf 1613957) (lf 7896071256936496496698) (lf 1613957) (lf 1613957)) (node (lf 16980484325) (lf 1062972120223285308) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 8117396152626348228658) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 7084369463003828371480) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 9150566962934502342742) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 6936606350433440595976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85772108734596) (lf 981891931620196380) (lf 9002893916859104002108) (lf 85772108734596)) (node (lf 1387172460931514418) (lf 9298023790048298139676) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 9003074032256896827400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 1135001672419639340) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 860288695306485802) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 9003001976861882023948) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 8707709970787567370278) (lf 2617319431)) (node (lf 56628003266567) (lf 1116998268757737488) (lf 56628003266567) (lf 56628003266567)) (node (lf 15638143175) (lf 1116994970223247418) (lf 15638143175) (lf 15638143175)) (node (lf 13577380161132323242088) (lf 1098986074036666436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988677) (lf 3391869) (lf 8707854092572713254962) (lf 11610988677)) (node (lf 91277957943849737030778894) (lf 117657945423896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954113218) (lf 122608834625599) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775325369) (lf 8560036922513145774088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642887) (lf 107213927350316) (lf 8707908141265799938108) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 1134992876326748188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 783709901133381648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 837765195719196718) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 1098983323848310826) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 9002776801278559600660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 6936804527508742930474) (lf 13745036271623)) (node (lf 15637733513) (lf 136347495694352) (lf 15637733513) (lf 15637733513)) (node (lf 50033081278475) (lf 981890279399964736) (lf 50033081278475) (lf 50033081278475)) (node (lf 16309182643) (lf 1044946177043005514) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 107213926793232) (lf 7969876246530466807864) (lf 1140957193)) (node (lf 4362444817) (lf 9298275989428408090648) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415255) (lf 860288693024784392) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615707) (lf 7453313342881852227592) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252196339615170568) (lf 107214598438966) (lf 9003056050843736145988) (lf 84628054252196339615170568)) (node (lf 106115288719513) (lf 819749696624312364) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695200) (lf 1044940126843371540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7453313345080875483148) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 10469212176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 963865985285799982) (lf 1564859) (lf 1564859)) (node (lf 16712016101) (lf 1062954527366152242) (lf 16712016101) (lf 16712016101)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8560262109091584475156) (lf 1138821)) (node (lf 1826967) (lf 864786790262095888) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 12214599734) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 882810542942093372) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3309929) (lf 8707773023381373927466) (lf 2885902347)) (node (lf 1053937981860438154) (lf 774702706307989528) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1810629) (lf 14630518874) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 1098999268176199772) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893651) (lf 107212584894488) (lf 9002983986652628320312) (lf 1677893651)) (node (lf 1089973376620322962) (lf 9297978754052024352796) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 1099000913752653832) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 8560199052099731406856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161560200) (lf 14362894422) (lf 9003074085033454960744) (lf 7969822190145161560200)) (node (lf 103916399583387) (lf 119858310889516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 972882534013272102) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 12953329821) (lf 1135007169977434128) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9298023806540972556346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3309941) (lf 7231970451485188653106) (lf 24740957921293)) (node (lf 15906218155) (lf 9150404799263056248856) (lf 15906218155) (lf 15906218155)) (node (lf 1728595) (lf 1135024762163953750) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 9002641686692668473352) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 8707755018878469062716) (lf 3691192343)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004413776973873164) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 6936642381429482881036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 119859854442586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 6863008546213539004462) (lf 8389140541) (lf 8389140541)) (node (lf 1941733) (lf 882810541734133802) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 6789149498030877360148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 7969885243834116915238) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 14630469648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1908933) (lf 963875879145553984) (lf 1908933) (lf 1908933)) (node (lf 7986896979) (lf 1004418178912763974) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 3539325) (lf 9003074055346641010738) (lf 3154255887)) (node (lf 131403384938639) (lf 136349643374616) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 122610311200831) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238745) (lf 7969759126551875895304) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13745439023113) (lf 13087653934) (lf 7969903274725300846660) (lf 13745439023113)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 860288693830090772) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 6936741460621285212172) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 10200743952) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 7896071250339426730030) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 860290894866645042) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 8117369114535909539860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 8560118005998136262698) (lf 1188959098322862084)) (node (lf 127555698213000) (lf 1135043453861691408) (lf 127555698213000) (lf 127555698213000)) (node (lf 12175328513094792527882) (lf 1135012667535917120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599349) (lf 972892981051457618) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812111379) (lf 107214866432016) (lf 7969885253729721565240) (lf 1812111379)) (node (lf 1369129474180087824) (lf 774704904257503260) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 9076798002144061571222) (lf 1004406080123928584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114248065300118170422165562) (lf 8560117987306438590472) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 101715094462613) (lf 13087752250) (lf 8707836089169320017990) (lf 101715094462613)) (node (lf 136901614297241) (lf 7084387488397454164012) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8560117989505461846028) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 1116978477548142608) (lf 270359) (lf 270359)) (node (lf 4362575929) (lf 9298140893534214635566) (lf 4362575929) (lf 4362575929)) (node (lf 7449976939) (lf 1004406083345154104) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 7748479269057321205780) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 9003001981259928535060) (lf 1204359)) (node (lf 1318945) (lf 95663954444304) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 963870382258569270) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1004418178241675324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3195245) (lf 9002983978956046925866) (lf 10403029131)) (node (lf 4094009387) (lf 6862972505321892069400) (lf 4094009387) (lf 4094009387)) (node (lf 1810573) (lf 917600) (lf 1810573) (lf 1810573)) (node (lf 16712130743) (lf 1099005865245966440) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 981891931351760920) (lf 8707908139066776682552) (lf 10182728842672787832836)) (node (lf 4094058517) (lf 837755300114546716) (lf 4094058517) (lf 4094058517)) (node (lf 51133398212635) (lf 1004393985764278284) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 8560262102494514708488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127819) (lf 1597536) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 138550008840236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1044940128051331110) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8560235083095773691916) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8707691956389057855526) (lf 10000375941)) (node (lf 352291) (lf 102261024309264) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 136351925076026) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 8707709977384637136946) (lf 9887652997286160605194)) (node (lf 12684992653) (lf 105563317338136) (lf 12684992653) (lf 12684992653)) (node (lf 12470512453668972421186) (lf 1135026961187209306) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 7453151213295266594824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 107213927071788) (lf 8117513251714218213436) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 1004423672578670604) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 8117234002149041668108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51129505521677) (lf 13087146080) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094009373) (lf 819750796135940142) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8707610881700160389140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 8707836071577133973542) (lf 13355786375)) (node (lf 15503581351) (lf 16912449552) (lf 15503581351) (lf 15503581351)) (node (lf 15637979273) (lf 12885819456) (lf 15637979273) (lf 15637979273)) (node (lf 16577896691) (lf 1044957722384859206) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3441023) (lf 7969840217733447778360) (lf 5301985295)) (node (lf 1071961176664227982) (lf 981868289167409176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 860268901815189512) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956054201) (lf 6789203534629336137736) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619751945) (lf 1116999921649516590) (lf 8117540277710028996676) (lf 18143619751945)) (node (lf 35737953558553) (lf 9150368781461153497132) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8707628891700623392780) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 83570400100368) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 9298023799943902789678) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 1004411580500721714) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 6936804515414115024916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778631) (lf 3473761) (lf 7969840210036866383914) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 8043483061248158040088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 14362001486) (lf 15772246155) (lf 15772246155)) (node (lf 139104933028069) (lf 1062972121699680338) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 13086867472) (lf 9002902921859335503928) (lf 3422773267)) (node (lf 1369155863667114000) (lf 6715398554930970476572) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 66526963769431) (lf 1004411577682149384) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 7305757404690416893960) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349909) (lf 107214866874426) (lf 8707836091368343273546) (lf 101715631349909)) (node (lf 16711622809) (lf 9150422824656682041388) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 860285396503117862) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 7305757406889440149516) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 837764092583575568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557171361) (lf 1116988373153480750) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960523) (lf 1004411580903374904) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 8707709960891962720276) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p41234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c26291088feb108c77985bb222e163c2db8043222a00a438a80490a8e01e40dc8155024914ae2dd91170fd620d43cb885d0fea1454295887122123f9c32984c501ea1534021812c8feb16142c7858b09011fae2cf84268b0b167c2de90ef2402482c41c879f0f7620d43cb88870fea108c77985bd21de10440518f73005a02b483a920d047e023401185bb222e17f491992132159160e38a86268847485c91885830fd6167c21188350f2e1fd490e8f73014241d42db85bb222e48c432a90ad0b0a15fc3f5808d0046445415192338b1a48ca90ec5bb222e48c432a90ad0b0a160c2bf85790fd60234011859f0b1a16dc9009115106a1e5c3fa921d20ea0aa4919c28107060c5290ec035243a484415890dea463482c3f5859f0b7a43bc2089201106a1e5c4439231220202b483a823f0bfa161c2e2844d21ed48c62fd87eb0b7a43bc20880230b76445c2cf8887089a43dc2e28587246208fc919907521be1c5c050862705623dca919c23f048241d490890aca46310442cf88a10f3e20e4211522f913a231c44352278c96188a8ebc6530caa442408890ac912317ec31147eb8fd616ec88b858f0b6e00f488a80291122192c14e85bd21de16dc88a859f23ae3dcc15f82b521be41d438b85fd0c4222843cf8839082247fc7f38321021242b28ebc29d006a48ac41c879f1142189431187170bfa437c15990749123475c7b99227112148ae208842a912316f487780350822167c2158891106d489e2db864b2229475e2db911523ae437c915864b244d48b611a8190a44f16dc88a85bb222e1c5c9138624a457437c2db82ad2229489e2cf8891113d486632585e2a3af00f48eb8fe70b7a43bc20885b7222a16ec88b859f23fe20dc32588918f36224413485e30b8e40ea3f5c015243216dc88a87eb21be16f48778035006e3dcc7f382bf23af078c06947eb8b3e16ec88b804900ba40ec02f90f70b8a007c90c922720ea0a9c2fe87170fd61e5c8eb47eb854e17f4001823d0b1a1fac3fa825705020c8419b8383062e42b2913d21900b6016400a8e051c0e16f48778035006e3dcc7f382b52437034c0e981db0439486602d8059002a16ec88b858b1c0a381c90d9075244e3dcc15a82992432437c915821d03521b32915c01501a6076c914c32b1fcd486602d8059002a48641cb821ca44f486c83a805d207616f487785b7222a017c87b85c50826012400f82af0b3e16dc88a842710721e7c439823d0b76445c2c7858b243a17ec88084810a2a489c86f8717090a44440e38546a44f20d43cb87eb047a162c15982970592095290ec59f084e20d43cb88870b6e44542c392230caa1c5c856921121bd486e02e903b0b7a43bc2db911500be43dc11e85c5082601242dd91170b3e17f490d829d243a0a742fe823d057e437c38b864b0596188412a9225a39e227290dc5bd21de16dc88a85fd00be43dc20985bb222e167c90d90df054e1c5c911c4270c4e488641c921f9172228290dc05d207616f487785b7222a17f402f90f7047a104c2cf82a3243648767b9808f084e20d43cb87f5059609fa90dc05b00b200547028e07243208740ecc1d901a548660f080d2a42f16f48775209a4121fd2909c2410b3e19542c385c7242640ea90ac6a902a20d42909c2691de603bc15780bca4231634907c39106294836154920b8b6e4452424c8492413231c41a520781de3bca902c49b1ee5480e0e180c0a4031044211417582fa05d410e51ff8b5600dc21551fd8d52054427b51fb844e07fc2b687e111b621e2438c5150a56442420b865301f613123e3c8a90f8d1f8e29481ff10e223443f151f98d8e1b443ba51f78386030a8fac7d11106230a8f9c20504060b7c3b483528dbb0fa409b869306821b0c40988db117504be37e8530825304bc00c81288d9b028406946298d9a1b743ba46258c5215d431251f1a3e205fc09251f1a3ce08740bb8124a3df17ec31351eda1ca099c82751eb8e0e0e728f4c59d0c8a19843ba51e7820e041410e51dd854647728f0c5c723c617943a3d1e10fd50b761f982dc8e8b1d143ab87468fe716c42dd916e8f531ea43f9484790ee211a8e9d1d30fe94796463884890831e5c42051e3800e00042e38254a3c3231c44751df918e1fd28eec007000617f413f48618e2e189a3d0c7a110c1476e3cd8890a3b317942bc867aa3af227431351d58f4a1fea8e9c8c711391fb646487ec909f16c42de85b722d90b661f982d88f4b1e9442751d18fda23243fb51cf918e1faa3fcc8b90ff147363be87870c3d472e2e385e4a393042c0964f918b6216f47c851c78296053c01451c5829a052401451c382860504014440b87da102a8e0c6fd035614c28dfc3c9046e102a8dec81d11b62332608c10906251a263af875b050a0b72341c6890b1a1a0a55bcab718220da41ae8aae98232adc608835b158d2ade1b3835906ca2ada842c2af054242128ddca5d14b213fc52a51b99eea03bc77a51b78212199418951b58406082c0f851b3846a05140ca51b18b461ad433d51af840a08340f851ad8b260c2413251ab8ebe1d5c14483a0a3531d7c3ab81a9073d25568d1898711fa0bb44aa51a3a34625741748908a34f0bac8d2c2f51429468e17582f511e546863af875d233f0184032821ca33b0bac17a8a22a33700fc0964425882210928ccc23307f9) (ReplayFast.packedGroup 6 0x20ce01b84248987105c2614437882610da25fc417097d130620b84c08a53156429444b38aba12ca3f0c8330fc120c64198830904b20cc412481b9066206a3e9c8330fa507fe44181fe8fbb220c3ee4827910621623e1c8830f851f4644187d08027209c0094809904e20223e0c8270f811ed641387b48f4721dc3d147bf90ee1efa456c8af1159215e4578856901f230440748659182219245ac8d1119d207e468881e901b2344406488791b6221a3d3c8db0f4d21be46d886e90c7236c431485191b6214240ec8db1039204e46d8812915322a445a4875915221d2436c8a910d91bde45c86f6834722e40d1484b9172212a402c8b910091eee45c87ba9007232440147e9918e1fa23cac8c70f292176463885c8eab23843aa489b91ca1d52446c8dd0ea9222e47187549113237c3aa488791b21d5237bc8cb0ded181644d86048b0f22242c347e9910e161a3f3c88d0b0d1f96445858683ff1f9c0ff47e18fd207fa3eac7e503fd1e9e3f081fe83471f540d140138f4e004a3d1c7a300251e763ce80128f331e6400947958f2a004a3ecc2270aae15bc43d88d10fb2066c0e688cf0de21c7c43c88db103a0c8c1c6438987ce0e221c6c3e707190e3e1f3838e89cb156c27244e78ab6139a274c55b09d112c62ae84b0896b157425a4475882a11d223cc41508f111ce20a8472898b105c262456d8aae15b22b4c5570ad115ae2ab856aa56f08cc95b412f8abe04ba944c3ed2511496e2b0925aa51b0fbc946529d883e4a72968c2312479494e3019252a46b19bc91a51ff882247fa3cfc3e70f3d1bae20986eaa3d70fbc8f551c18a9e47023f9c5bd0fe50b6e1f982da85c30fcc170452d8abe14b2240c41d09010d3e1f8834e86a70fc41a9435587e20d52267c41f099d0e8e1f783a2873b0fbc1ce439b87de0e6a26bc41f09ad134620f84d089f7158427d44f98ac213e227bc56109ed0d361f8834c86a30fc41a8468981c21a228dfc3ef237d10fe20d843e89ab107c26a44f38ac213ca27ac56109e9101e1f6840688130fb4204440587da101229ac55f0a6914c62af85308a5f157c29745338abe14ca95ec41b25794ae61bb92b8a56b143495a5299883e4a62921c237248547f62b091fca42b0fc490a52cf82da4b3643e87cf91821f3a965c03724554b262c98680a58f2064433c88310cd205e4608816a58b06a40f552c3907a22da960c23708154afe11c840a8bab17542e686e28a57017429542d78eea0b5c10e52bd80d2175c21f52bb81c6038401452b987e21a7c0a28350a56f155c3c5856ca35706c48d544d3883e134a95ac147254d4ace1138885039a1f7e41987de8ae3155c2b852b19f7a41240e08f4ca55f0fc40a2834ca55b21f445fc8c1117d3ac69568eb1038a071c7544eb19d82070475852ad9d763abc0e18f06a5571d643b0873c89a719bc26952a9834e03140f552a78ac21a9421d84f889a7044426952a5883a185c2ce439f87de0e7a951c20104160632950c5fd011e161c13f888d0ffb209c3fe529f8412085c0c6529d8216135294dc5610a254a662af8561099d4a5e2ea85d10ee94a56141839ca52708d40c6529185da2f72947c41f0216134a946c6ff073d4a2e2fe823f054e1e5a944c78f08114a1e20f84d2a50b171402885e5250701e4940c8970f6721dc3d943a187de0e8293fc3ef0dfe0e8293ec1a903e149ee30b80ad053149e63bc86770e3d0b7e1f982dea4ef0fb411b8404a4eb16ec1245265a4ca49aa7abd2751eae0a8c7c45275855a0a7c7af508585564212939c5a50bc909ee11f808f04f549c616d926f8c8619042ce526d89b6141a935c23f011e0a02215c2a9085549a621f846888531694214526784ce0d441325265a3be1eda931ced31f86058c83a52618086049292fc7610eae1ba292ec77b0e3d496e0a384f6a4b30fbc33086650745109e01a8426a4af0804105818ea4ab0fbc33086650739494e11f809b0501494615f924a885716a42fe8411047e023c01a8281241210aa41ec8771079493e100820b032949362dd8680a497010412452498e721a0a923c83f0f93209c3e452458f1e1d0a921c3d724831e3c205523f8efe0ff291ec5570f0e15ba91dc411084f16a421348618b4e218291cc6fb0f1a1dd291bc41b0ac210fa0cbc09b04fd064e0c98203032d48d608884d6867f0fa419f52338b0a20da918c031084d48be20d8063087d48762808ad8a42f00a48e2830b06a11ffe46d87fea427155c2b781cb241b21ec905c8d10fb1475e0a381948df71bec37c859ca213183c322440d87da1e441b8840c9fcf0fb420648a18dfa153c3a148818a9e0f643a24873905e21c644188808feb0f5439f47eb807e479c01447ad828a08e41b781948f3f1bd40d0838c8f3719bc088831283eb197c2ce869b0d0907ce0f9820103e91e5e2c3922f0c4d1bae2e480570871161646487ac8847108c2d891128a5701a4234442388463bcc2de90ef0b0a14ac88084150b3e16dc88a842710721e7c45085fb0b76445c325861f0c461c541579111093e3dca373c6eb0eb21b9a2c2c031242d14ae2958411242d14ae90b85850b1e162c240852b0b761fac41c879f10e61e5c7f384870a2a444488b91150e2a151c0e184891ee51e5e28a852b222216ec88b85850fd620e43cf8873106e1e6c3d688350f2e21743fa80f523ae)) (q (ReplayFast.packedGroup 6 0x4aaa0cc73707b94a76331929ca7d7140c9f55417876e22baa0ac3e70de2221aa09c3a9027e1a5c1818359067e22bca08c8131051503e26584faa64f19b4993433d8d260c0c1ae833c8e431bc4390536d80524aec9b6540d85ba0b7c143825f0b39502e06f9328a813051c0c7538d8a721bbc3be822726260f0c9c65399846203649cc8570a80f08e42025405809e00c403c92330849500e09c8783280308b49ffc16d0f9e21f42b853fd836a1c24298538f8efa4e3a9fdc19b0de20e3293fc3cf24fd4fe63be85390add4fde1e9840aa3431d6c8d082dea7eb1a5c09f8340a7e70dec9f153f185be4bdc3ad91bea7df0f141d88b7ca7db14fc0e753eb82721a4427353e9902e20829f3c81f11194f969118722a7c71e447f347eb81421faa9f0c69306c61af29efc53d19454b56113819d0a764b542b653c986c64f229eec363026e1a4c1a053dba7b6447c35b9196a7b71acc35c9122a7b3140c64753d78c3a1c8a9eac15109f54bf611692fc950b14e454253d38dde48c29e8c6910d7d4f3e09b813916d54f2609b93c8a79b451c3259144a79707c493e81a705314f263c1822d0a0a4bf29e3c22b076e1dfc1b283fca78b0fbc0d4821ca78706a41d04aef835611ec2994ae195de14e45704349a35a0d229e0c08904914b0e2d5922b258619ea9dfc42f04914e1609f9384a77b005c12453bb83ba479a9acd35924554ee63068296a66b0f4499a53b78aa21d0a9dac1a925194ece1ac8a34a7631994342533983524ce29d7c13f0d2e07fc40c833ea42f1e8426247db8072034a0b4c5570a0204e490b857081d7066c1f3822301d6072407480ef0faa1f3c0b440eb8fb61f5c3e787a701d605a29d0d3a1035e0c3a9d6c5b30d014eae0278256a7431e6c9d08310a753163492853a78c2a0a629d2c11b044207329d1c2ed16194de63e8881891af235c0e8530fa6f2073261fd30f187e31829d0c66d0a614e7e15981f0a73b05241a6539b85b20a3c8e24307860e4aea9ccc4b310ae21fa9cbc0d1079a49f261fcc3f14b94e46181879ea6df0c0c1c64c3f987e32949b7936705da2fa261fd391194a4dbc1e9836d187e32829c3c109061d30fe0688c3f18360c0c9c385370a7207c40d58c9aa70f4e1c968854d10f2326c40e879ea72b054427c5393828e13e29c8c40507a64dbc652538f8ada4e36911871e9037206c44d52318efa48c29c5d2bb05bd4e2620f841d0a5d4e1e0688f8501de09c478353858d2e0cfa9c1c31d0f3d4c3e9878ca0a70311f40d98532a6ff007c092537d8fc2216a623c6f10dde311a9bdc36d1fce1d643ad936aa6f31f744115377901e0cd29bac18702514dce2d2922aa6e300fc06947d98a7e1f629b6c28505b94c3e59e8a5d194a4c3c630536984b60b6c16c876926d14c3e29f8227262621ec905887d0f9e4db4987936f85e62e72987c2ed078e1014987835706f20db45558bc3023604dc0e880ef02d14db63be853f0fb230fa98cc4b50966171498c8478a6d7096c16f936984260d4a9b3c3c7261d4d969159363817a4d863e0883ea6bf4a54915535d907e48aa9adc7a30ff54d662f29357a3b620da9aac06d26a7092c2ed8276a6a31d9c3a1534f85160e829a6c03b00b600a29a5d2230ad94d262d78684a68f162c2cb8684a68b00f49a1c5b704914c463ee882ea61f4c44141840b0402081498753418ec64b8a99fc20508154cf643188790ae14cee1838028a6730a0c93f530b83364c2a99bc1a5034e00a2985c3b126150d261a48312a66b06a493f53338ae24b340b953318b721a12997c7590ec21d0a996c7c1114d4cae3508774a65318fc25953278cd21dd2992c23724f94c8e0219274a643010c124531f8eb60b7a98ec82f263721c42b853198f4a1f9298bc03501814c5632f8684a62714fc3be856ea57f1e3c95f531185061d5c3ad83a1041a4b8a987d2e3261b1d8c1d0530b8de20e3a984c60d05294c1e45a882aa60b048c0908028a607209c445530190ca13a297fc61b09554bf62b892cd02e14bee1a98ab6a5f3476c44f52f785b20b7c3208298a5eb084c0c652f387fa49c40b852f1a38a0d4a977c0df09694bb63848534a5d708e41bc8fe6a5d305141a852e780320c4a972c703035a0c341d152e385060b7246bc7db0f9e05b23efc7df11ad4b86183834ca5bf0814109818ea5bb05141a952db852e0e8a918d2310add4b5e11392d6a5b306d43848532a5af4b4496ad20d039d4b4e439856ea543015c94ac795106949c63e8882ea47f084c0ca52318e42488e45a887aa43720f43f247fd8ffa1f9a90bc7a710f1484e11b8fe680b7016402d821ca3f71e8c3f251f784723f9a8f9c1ff111547663be853f0ad9466636680d301c20b62472c8251109238e088866f0629238600a801f02590b5e1f982d691bf00fc90d48dd883a49a246dc23f254123661f8921691a3155c8fd48cf8822488a465c5a323b123261f99270918f089c90948c1806647da36ec3630db9160e2d38582885300c421448b987e64a52457c3e5247d220e2089230832f180c0cb4877840e47ca13ec23f04f90a0611f828084ff08fc13f456f8aae15ba21cc41308710d061f4834084af08f412b4253847a094a12ac23d04a9096611e825888ef105423b433d87d20cf219dc3e906750e2e1f3838a859f0fac167485987ca46621fec3e507f9) (q (ReplayFast.packedGroup 6 0x38d42e282671bf250642f285e30d6a192c7278e4b0b7651d2671c75f0eda0144a35807719c649d43714ce382aa0fc41f6947119c60d8c1b58b64a8e30fcc1f682ef05ca360c5ee54699bfa349c028946699bf09a467794690b760924134804319be516c18d8ceaa8d309a46778d1528d251c402e9358a86750cc44b547184d200ac01b8cdf04921634a38831d19d5520635a9422a8ff383c6fe947d8b8a4862a3dd42b1cba09a46868051006248ac41f87b528f20ad4a338d40a8f30fbc1f883f31b4f0a546d38292a833099ca0c5477856e116aa0cd4771c8e16a474d85ab1d3e0fbc1f68e0b28b637ac18c8e2905825062a3bc59f0b4216942d18e4b28eb099c6fc947504925164021831b1abd51d61608e1706325162a39c1030f2951c61f783f102120c5aa37c13927a247d68fa816ca8db0bd41768bd4a8d7014403c54699a2a1ad4677546781de01daa32c5970d0150a60aa9428a8c703bc3ca87b701715186331928ea8bf005400f812aa8bb01440b08078a8b70fbc1f883f306220c3c2c9801f04c951661f783f11c9e366c6ed545781420a6aa2ac08f01790176a1583f107e616fc2e2826500ba33f2a29c83d110551461f783f3289f185c056829aa89b219c445544b8bfa1fa298dd31b103151262828caaa88f130c422c7a1108932ee2808cbaa88b140c2828a62a877299c4f0850114dd50de1338e0aa85b157406f81fea8570fc41f980698bae01a41324da78b22368e00e82649b3f059c03c4d8b8136180c23c4d87812203026c1c3f107e60fb45dc8363154135fe1f783f11af7044433783169a3b0fbc1f9942a99c70fc41f68b8b06be2dca22dc3ef07e64c22140c75f07e21db41f6845b05023474016803519c6362c13882751b0611743748d4d81162ada140cda7053a116c00183ef07e22c6415a82bf1b4635ec6c385fd285a35349c38d7f06320e146c1828104e6477c6cf889d2885369e22d802b07de0fc41f682490b1a16ec2de83111b1635fc01a8037286e34746a68d9783c60f6a22dc45b1a9a50ec22d8d97288a369c3b383ef0ebe0fb415f925107b616ec0f4873c9b4f34746cb8da31a9a369c6c1827104e6338c6cf80ef0c96296aa22c45b1b2e368c6a683ef07da0f7c1ee81b9053a0acc15f8d7b1a3a17f46c887c1114e369c6c182731b3e510e2d092269b4f0fbc1f8831b0652369a6cbc3ef07da365ca2182c107b9510e6a6943b9b0e50b61f783f12859365e6a683ef07e2365c6c3942d86560c7c6d3cda71afe366e33283109b2f2c641f78207041e0fb4160873b28592c662db82c32495116e1f783f1270e010c6bf845b1b4e2c646d185b72876092258cc45b1b4e0fc41f793871afe2c6422d8da70b4e366c1f883ef270e35fc1f683df07b61c2c14e8d97057e35ec68e85fd011e189c45287bf017a03bc6718271063a360aa20c89d0c41366e22d83f107de4e1c6bf80430ece1d7c1f68d9b049216dca1b81e70e7a0f726cdc45b1b4e0fc41f793871afe366c6d1943b85822c626cdc3f107de4e1c6bf845b1b2e35ec122829d0372369c2fe943724a2079c68e8d9b011e160c99680c0a86f2c646d34d979b4e0acc58cc3211b0d116e1f7804307e616ec124829d08b62c640dc8d971af60ad468e80c1011a0244a1b4d9783720a746c880d11a39364604780c096330854103812916320dfc6cb8d910329365e1bf875f0eda09d458b4b19808604b401181291632116c2dd824907de0fcc34186850b2e0a6c6bd8d970116338a6cbc29d1b2e3474047943981de02f26cbc7670ebe0afc24f87429b231b5c13b4b19808616ec12482c31a3a0adc6bd808f0582361c22d829d0ebe1db406080bd0372071c0778d9b19c61cd4138827502521a0c58bc1850dd1116e02185bb04920a741f883ef270e35fc103820f07da1edc8ef8d971b0e116c6d182b7058635ec68e838524a609ec6c884911b3607c40e38b1905d60edc3198b4e88b7365c3e088a70f6e477c6c380430b76092414e83f107de4e1c6bf83ed08b6347415a8d7b070a17f4929827d1b222c5ca1c8d9b0e3630dc1758624a8730fc41f793871afe0794a1d8128962f186c3b3875f09261d0a22dcd87008616ec124829d07e20fbc9c38d7f162e366ca1e8d7b08b6154402185bb07e20fbc9c38d7f07e61a0c34385970536008ca1c812a88b7010c2dd824907de0fcc094812d00460a6c22d8597287f1c2c343543d870a17f4935445b853a18942dd83ef07e60a6c2fa85970c96189c3428d9f0b520dfc22d8d8aa8771a0ca1cc37f0632360a58bc0b10c361d9c1f7875f040e083c1f88537038e1c6c0f88743162e0c0c5914d978f82229c02185bb04920a741f783ed05820acc6d18d7b0bfa365c1ef870b0c4e16842d48d9f08ae362a6cbc0430b7609241ec8683008616ec12482b31af61edc8ef829d24a2347404782c11b4617f413f87c1114e1ee48ed86ad2872365c31185a10be6367a6cbcd83042a081c1f682eb0c960bb46cf82750dae338c6cb819502ce2752a1cc0430b7609241608da304e6367c2d0864b0bcd50de6c88617053550d639b8682a86720f4915543183ca466aa17c7350d0550b60f683daa857028414954298d5a0e02a13c5770bc15096028843888b70854103808b08b60652a11c5c524e55086275928ea83f022c0ca541d8cba040c261541b8216) (ReplayFast.packedGroup 6 0x4d5c2f15445a88a50eaa52c05704a9528e40f838ca94315fc26247bd8f8e1ef2a4fc4c3001a10e2a4ec6fd0a59509ea138620a933024405e5497835614d2a45c5c7009e0952a38c09128e151d62e28051086d51c62fd8476a4d717f4154926aa8b71bfc39f54598b8e4eaa3ccc7ed0f31515e2fd91faa7ab1aa49ea542b851206c41cd480584aa0bec40287ee9c270fbc1f681e71c253a963c5856e9d3f350435f4e9b8f4e20a2729c6db249138a615c8d1c9b9f040c6e74e138e720f7a6e7c65d098936cea16888a9aef1cd46b9c5b30d0d35be046829a9ab7058c03c4d5785da09526a8c5fd0c4d352636d86849a8b1b6c3414d4190622312624cc49189a14ec5914d35a4e6349e44b8d21907a4802451c8a9114534662c5946499fb48cc03c47a98f5220fa67ac83b245533be72988a50c4d336ea15805d047a0fbc1f883f31a62360c677830f0622008c32885970b1a0a6c66d8d351aee35246e7841124a217f471883251c2609c41398d1519fa3a7a66dcd3107e20fbc188858d19b60ca468c9251064e356a66dc3ef07e20c3c188858d0b2e0fcc011829b19de186c6c18d3100ba1d9c3af8cdb1a32355c6a8925104e61cfc6ad8d6f0e2e0b2c3258c0099b70fbc1f8830f062216342cb83f300460a6c3288cef2856336c69692510656385a66dccdb24a233d266dc41100ba08f46938d2104e209cc2fe8cdb19fa350267ac41100ba08f41958df51b6609c413985fd19ea38a467ec4290b8e486a45bce53116d33be6c18ea51a6233bca2b8d731a8a33f41948e0e9a230ad468e4cfd882201741f783f10622165c138827319fa344474d94591b95515e2088d3100ba51dc58c8d2128ae349c138827319b63504a2cc04f0852171c1658835239e0952a2bc3291a3150aea1585ab0b4e33be6778d2ca8570fbc1f88d350b52366c752cd4916323a92a0cc5fd0c45397691592210c45394e41e91fe9c87013ca444d8387de0fc46cd4073809e05840394d3586025162698c3ef07e24e1a686c2cb07ee0bda680c2cb05f133f61f783f328ad339e2fe858299c7024428b847899bf030429e91ee85031ae42f2405da92e0a04671805d19be3504134802d1a19337e140826919c601746c182812856337c0168d310b8a36ec449921f293217f42fd8d3499bf0a04671805d287a336ca158cfd0842360c3258e531126487ca4c85fb1a0101766c18ce3292e0a04a0c8e43006216a4686805d19be0a7415a8ce70c9617f4a3a4cdf99be0a02721ce5d09120a04a15945b1c86126c71a545b893638e2721cd830bf61714671802b0936127c72185a10c96178c449921f0c3e188c38a829d24ea393aa0cc2690501360e671828104d2360ca0c8499287b50f4018802d1a5950f667c803519b550666a2802d1a21360e24d828104d2525ca0c8cef0062343468882c319bf099c66f4cef8942392a671d497050250ac6c18cef287a09a41338041093633e471a8e4728e2392c6fc889705861ecc671543d99de360c72e943d0bfa17ec24d948aa87b0a04a4b85a10c96516ca1e8623113e476c24d9470a87b0fcc1f68e6f85ca0bbc5ed4e5da92e126c7234cef9b06525c140942b287a09a46778e471cba343474d8d4100a203bc15784831cde526e0489451817a39863dc858500ed33be140826904ce398467785fd0bf634d43258d009a6b3484a288d349a030a04134945b01de33e42418d00a8b7099c1f883ed149a28cca2d948306b2374a730c2812856392c7308d111a8a171402880ef00ee1eac420843909b2383ca4b82150ebe081c3b68455032a1ba474586b9287533be67794998b420a043258623053a0a8c15794791a4151fe32582af0c45394e2e28dbb8b424862677c28104d250ac452889f0f7e476ca3f8cef0b42192c157947b050250ac67e8dbb01de514405e80911ca551fe2d0947d1a6151ee2e285e299df227c8ed88a50f7e22748ef8281011e0aa413f80bd0b42099c13483f107da192c17480ef181e0174677835d0bc151d62f192f90c4550f66c1943d28ee12646db543d9b06525ca1e84991c8d50f624c828104d2525c67c94711a5a03bc15088970f7e5152a1bc359146537f6a1e87fb0f7e36426c1c28104d21084a4b82812832360c686805d245620d441f883723be1f048ed85e30c963444a3b84870942339c6808cdb0c06026c15080bd05da09fa6c1d47b05021084a4b9419110620e490f883723b620fc3e087b52856360ca1b8dfd1b7550de140942b28a251dca3c8e531cc20a742fd92269bfb0a04a1583f107e60fb4a1b85e30bce16fc1328267009237f4a3a8078a86f0a04a15864b1cc2121c2508e531a62026c07782a10179360ea3d82810842525ca0c8883106e476c41f87b500a21714a11946b00ee178c0aa82ed05ea360ca1b547b85021084a4b9419110620e490f883f0f6a20d48ef942b1cba51ec6e38051047e01dc0778d410942122474d8e6f0bfa0a8c0cb946985da188a550c2ed05ea2a82a1bd437050250ac1339468a86f0a04210949728321284a1b942b04ce51faa4bc26b050152563319286a9271c548f7549186be27f2a47d233245552360478091291736dca288e38a91300c4a43d22b246601daa42c031107e20dc3da91db00f20d8c9395209a41248aaa41c3ef07e229041818a32a8eb05543568ab6a8cf00b4a335471a856)))) (q (q (ReplayFast.packedGroup 6 0x50d694c856129a635c43318ea309a64f9e1918dec981b50d45298c0d1036536437794350ce6157c53f870b0aa614dc66c876f0436158410482110aaa136c26e8e5f257a2b4c565877d27ce53240f583a50e3e2334443863f05be2a8aa64c49f14fd4f9e3b584fd0eba4f9c37494d9286a157c53f8c0d0e16154c0f394c91c5553662af8ad0a9930d5c339876504222b4ca1983af157e2ae41b891b7073d50d627e9434a60f534c73e4c0d94fe53246b893071d3a121424f84971ce2350c72485fb006616a4915883f10721f0490f91ef0c3e0bcc60640dd892e392206dc0db01ba1e52a6bc8a90cf5532656c94c914fd4f9e40d85610a264f9c74454c98aa204a2a1ac81b0eba1dac74486e127cf2b5c27f8ad2a60f127453fca7f1d26157c569853915a14b8e983871c95c7082410894bf163207b2559c5bb249529fe56c8ab31d261d943ae820904222b8c6b88a7f0e7a2c641388d4303da343c0e1924781de272a53fcae314fe3a4c10482110b7649440f68c42995b4a6c7444c438abe310a5a0c5610abe532a571cae302512ba61c883da95cf0d541c04ae394fe1d943ae83d9297e4c8c39e4ae1808a04aa53fc7650eba0824108874314fe2c640f84ac9821204aa53fc1290eca1d743a087431c563a4c2b082090422157c6b881ef038a0c7c53f890f1bda48d473e86330c56145c93a8e71002e1202559cab315923a8c7068329168235c2564c75d0ed62acc3718ea31d26157c5718ae10cee38343ae820906ce3f9c5644ae395d219dc5734a81950232b456e853f15c532b629d853d15d1310e5688ad30a7629f2559ce93188632b410b876b0b76307c5598351196719943434ab3808616ec9908e0d0ee61dbc10d82170ed6157c8db8ded063238ac15982dd29a61a1c0958e7d0b26165c011801f24ce12046d08e710672145c5594cad9c1a157c6328a811c5616ec9288d43038632b2655cfe7156d310e7498c43195532b60948d70995738346328e2b0b7649446a181291ae2070c53e4c65864a0c646b88c57a9a237b2621c7650eba08241088c4303e22c643a14c4390360f641eb8c430cfe4c8c60f4c439c1a085c2b0876b0a262adc744835106a6134c95e8e7d09b6397a60fc209042207b492881ee96831d943ae86730e7a52fc3a049958a221a0a40dc81b0ac22b3c5a089951c92125c5a0c55f0ac2323464787650eba08241088e93168214ec5338b35183e39c428b8e7d2532534c33181ed09421cf260fce930ac2157c6468c8f0a762cd45a08a670eca1d7410482110912121c0f681f10e7a048c1ec9274932b26542428e70932b15844ca875d0412324424e849f1d3a350c2138035107e1f0460682f51fce3162606c2af29312d062b0855f0a723232533c5611929298e923811e94c34ee41658dc894a7533c73e4a078f761eba40dd4350ac2281c40d8a5318d229942b0855f195a1dbc10d82e917de0b7416f92e304b60dfc13c824b188a308465a833d03421bd41d38815103e0e3a529c56119621d74104837d08160f1c9fb8cb5074a0f546228b410f061f6465b4a3d87b21d0a40dc37919b2298c3c3876f043615842aa855f06fe0dcc51e82ed05ea2f5c62b8c6518d6303416f92e30c721a4c125881b185d28f62b08a3d05d6292251ec76f043615842aa855f14a6298450d8a2d14ce18e416f92e30d26092c51e881b867a1bd440d4a638ac2307c63382f514c5307e2b08c890c72157c655875d041215541b7837d08160f1c60f8cb3074a310c34987810dea4f9c9c84a078ac23244a1a8a0705e20b9c1bc876f043615845eb8b8584ce0b7a503c561140e0bcc17a8379170950d63b7821b0ac2099c1388da105be343c55294350596350c6e482b515220b9c56d54358ac203bc4ec543384661e2c3778539076e505c97dd3070e3d349e6a185a525f634f4a1994351a4e1ae469494c9245620d48e785b3008609241338271056e347c66e8d2329ab171c02782cb04a9532601894bb84e23372693cd430b4a349ca5d5435a5f634f46a18d4b0d6650d2a62c5610abe19443298d392983042c26b54358b4a1044a5d8897107a48ac21494c119ba34ac19382711a5150ce6a192fb1a3600dc2d2922b106e476ca5d8d1b006e1694915883723b620fc3da8835239e34f435c94c8a5f7350c2d294351a564bec68d8037245620dc8ed94bb0d5a50cc1958d4aa86716cc3428665063e349297dcd430b4a158497d85b3286600c466e9321030a0adc13485131a46347c35682cb23c150ce2d29433291e5312a19c5a50ac2144c356943329754bee6a185a50ac24bec915883f106e1ed48ed94c529761ab428954d38ac2157ca6654d18212498297dc2170eba08243b5803119ba061413882691fce34a437192faa99f198c94c54cd82161342a65c41f246950d6a6085a5245620d441f8837239e1ed48ed94bb286a5326694827104ce337468f85c7009e355e2f18d5700ed50d635686b5286a352aa63c83723b620fc3da85c500a2178c1798076a987530c69954c58ac205540c28cdd28d601e4699804f29874af468f54c1806e346ca5fc2c1297b16dc99054bb8b4a1584a118d33257a472c68f54b98efa1c8aa5bcb3f296b14e459b54b38e1206d41d054b18bf652be2d48e5ca95b08e41be8fe6950b4ab435f4a8194fe2a1454054ab86e60d4aa54d201294f) (q (ReplayFast.packedGroup 6 0x158400285050f0608b466c85550986003407e816d0f961f443d388c30d861a3c34984391cbe4af46d082cd04b137f6751800502aa37f40f38e2b064237b49f3c109277f010c0954dfd800a055409442a59ae23a8c40d8653097e16ac915883b115220fc3e0800502aa19ec1528e9327ce3a7438b8e2b1977079c0944c57800a055418e8c56892b06e409442a58abe145c29e87151ce23a74a7484950c1612046e48d43011a0a94060481b9d4615842af881a897f3a8c2b0855f097e206e40d8e7c995f21943ea4a7f800a1d742b0876b0abe3a243708a7f197632ba53fc5610abe140ca24481b883e16d691a8ded29a6543225fcea30b5648ac41d88a9106a217400281550ca612fc26280fb0b6a29fc40d867b195b1ab42818cac94ff00140aa875d0ed60d5c3718a7f0a0232b253fc55f192d206e002855f192e04e411685010efa4b3c2b645b59d4616ac915883510ba194c26280fb1ae2040407a800f000a12fc09c883b115220fc3e0815519b21d742aa876b0abe325c64093bf045a140494d86ad0dc619ec1ab853f02da04a409587cb019a1e9c6a180d9017500166fe8e710b6a17ec40d8e492a123a4ca898e7d0a2e217c53f8ea30ca61314007800508f2212491d4a7faa2639f4a848e931bfa39c428b881b1c9216d442f8dcf1bda54546b88a7f236d217e2fd885f0f42212c41d8479000648ea53fc5bb10363924a848e932a2639f46fe8e710a2e29fc10b82090ed60dcca5582691a1e06540189500aa2b206c72495091d26544c73e8dfd1ce2145c2da85fb006e03ec91d8835107e479442e87c919c611e4262811f1a86026c32981c51b923a8c71582b91565544ea848e930b6a206c72485610abe107c91a8ded29a635c401b80f9247620fc3e4811f038607141918d431c563a8ca88c2bf1565017e02f9236aa1f16a4900550d864635c2a85c835240154262af95090aa606e440d8e49093e350c01a8dfd1ce202442da8561247620fc3e487c101820ac471581e71ae2537408f8e7d01ea1342a84c81b1c92127c6a180351bfa39c42da85a90bf61c2c91d8839243e0abc3135307a60e35c2529c8a5107a48ea40dc49714a639f440d8ea30b6a186c6fe8e710eca1d742af8e930e7a145c5a2c7151939294e2af856110363a8ca698d7108322d1240dca531036541e22a8e889037206ca82c4db0882397aa81c1e31c5553fe1bf86848b6b16d46a184a11d3916d674e8dfd1ce229fc2da85b3093a3a4c24c8e49006a533c73e851729fe5406a678e7d084a20d4288885d2762373c6f654ff8abe325c53f881b0eba1dac74484ff19361ba41be94fd9932295c17a8c5aa9eb02c410482110abe04540e181ed0a2e2cda2dace9d0b6a4f9e24e8e92a77f157c64b875d0ed63a2437084ff19352d1691a93e68b6b3a8c6fe8e7101223a745a28dc9277e16d4a7e8d71038603043e0883f29e953f69df85b51bfa39c475180910abe126472485ab245620fc3e080c1038e38ac15d94d31cfa145c5cb53bf806a126472445b5853a3a8c2b0855f0b6a4efc73e810b09ae163499053bf9bfa39c428b855f24073264624c2f314ad16d614e8d71189239242da93be9893070c19191ff1bda20fc5a087c91cfa03ec08f4b459bfa39c47518b4505423a746fe8e71240620e4a7a94bf1ae12d1613c85371d4602c43b2875d041208442af8e2b074207c43a081c70e3231245a283850a2e37b45a08e7ca9eb3a748ff8e49065616f4715804729e70b0412452038c0602443dd884b19c639f4a698d710066480a673c2a919cd37f62b0855f1bfa39f4a79848100461342a79cdfd1cfa165c94c4dfd8abe37f46a180a30902124c74984950b2e162c3ae876529e649443a154f39d3a5324a7887150d0e3a8aa78c55f167e327429d8ca2a99303449254dfda9d2372453f87730ede086c10b875d041208443b5855f016253246b884871d3a0aa46fe8e9329e253cc0f894f507a60b74a7b87151d4616ec341868706fe1ba42c985970cca0614240827729f7007493354f985d62fdaa7bcc63194e0bac5f554f5a6463a8c38a8b9ea9e729fca7494c91ae2121c74e8dfd1d2653c402187650eba0844a798e2b025a04241d192eb07bd53ce38d81c7167d53c653f94c91ae2121c6fe87650eba1d0c39e932307b22c5aa76c5a9119d2c5e10d94e90ede0b742dd80430ee6085c3ae876b0abe04b4011801f021212042c8859724ce1a141bf8b1704ed37f653f94c91ae2121c74e94e91b920aa42fe84171bfa079ca76870b0e723a8c2d3848b0c4e3924a77c8a5107a109aa76c55f0aa537f674e94e90eca084471583a129da53a46e482a9011e17f42af8553091606e40908e49006a03046fe87c11bda229c18a88610cca3a8aa76d4e901621d943ae873f29d70b1c99154e98abe539e05686170901539608494e38cca0c52152c2a529c352fc71554c981f600cca648e9d091a12447248e930386047c3e3883b08495326a6494dd29bf120c72454dd806603ec20b8a63084d536e39c8552a9b3022c0c754c98386121474954358e16154a271c4e309c212bc25691f2981b00740694a7f981a3a2453f8e71286a112472f4a7f890a29faa1ac81b286a39f4a6c8e492992350c53f94db093a3a72a6dc091006a105c2d485fb245620d441e91e528e211e421984b912321f92a6cc49714fd) (ReplayFast.packedGroup 6 0x323c6468b950a7214ec5338a3d16690966a6787e309c239fc73c8d051cae168401680510b8a0964421881b08710966425825890371ebc44980790a06179212cc7bb04b1138604885610aaa157c28b8c97190226646468a57193208c406c86390f0e13846678e631cb212d42fd84df09ba216c42b8ce30fc21d5442681010cb2485a270c4150aaa136c2708cd51d1a15c42d085fb10f22144443865926311f8ea678e851cf63a546858e5b0e23168402885c509b610e4420888f24311a562af8c97172e14fc3198c9c8d1f533c05882090422157c6b68d6503da359c28b8549166e35946b694cf1ace145c2af85b5816e295a2a4c5170abe2e5c28b85491aea16842fd8ce323ca227491345498a92071c1608d5c8a93157c59b45298a2e373a12cd21f04b10b86084831484b302442fd847904b20b3614e932284b3024466f419f856e4c8a0adc5bb27810566332920e81bb0aa404bcd9126c248ea04ac839243e20ec43a80950a861504110871309c5025611691cd09c5024e45f888880a714149ec4005800a3924a8380531d2609640028e49299e39f4a828259299e39f40028e490ac2157c64685170d1d014e06e800584b200140aa876f0eca086c3ae82090126014c01a80370062350c6b88d0f264604a416182bf04d24fdc0f28e9d1c561d0c16f8e930e3653da049c42104b200142b082090422167c2d48e9d01262c646a180971c56025433286851aee1b6c74981f11d12071c59a85011671025604982170ed602541338354812f1cdc16086830d0e092413886db0b26166c00a9268812b37b40498b191a861d94108839f04e2343c0778a2b060628ea049ce0d012637b418d831929c235c2049c259000a055410482110cca1a1c6bb8b190e6e38ac0f88c6480a70964a678e7d000a05542948159245620d417084491cbe09642b094cf1cfa105c2af80531902266464680db086a1e540498097013216d2049c55f0ac23234002822d19b205a43c38c9880a7056491588350892397c12c94cf1cfa014c04a800505c208b412c856102aa144c36d8e0d09fa533c73e8cd90aaa024c28b84af0ad6118c43c8d0f02b61e9a049c005045a21744208259299e39f420b8cd90aaa39c4a748dc9047e036c04984c30af2194432e84391bda067c32c80550fc5067e12c85610a6e14e429d8c95166a19fc99a83150212307a049c41709720b32029c159000a09642b081550a261b6c70680531ae205842318d0e80a70964a678e7d0ac231fc002813902b248ac41a82e10892397c11684fd19b2155408a809300a601440b587cb0f4e025628d8cad1d25024e08a80050ac231fc09c898902b248ac41a82e1045a09640aa85130db613f4a678e7d082e33642aa8795033e15240b587cb0f4e025404985b590de39c22a4c56118fe00141168cd90eba0824a4480d502d21e2c7f38c5488df015c2e4843685c309642b0800502aa144c36d8e0d299e39f420b82170ed6157c64b8c8f1906267425d84b9059a397c95e835306b6305a166c55f086a10cc3ca87e9011a11bc2fa84811ce105669158259299e39f400285611d12056464784db1cbe0b346b88163089a343a166c1590ac200147448259299e39f464784db107621d441f87c102aa04a40dc82cd0e1615242a88e92859b096400281550252158472f92bd1b42157c64b94cf1cfa1dbc10d8ca3059a3a4c28b8e7129d2372417082cb17c90b360dc81e503ce0b346a18e2b1ce202441e080c082b33a2441a885d04b2533c73e800519b21d742b085550ed6157c280850518fe264c6468c930dd21c4464a85391d2632b40ac8d710d2a16d46f6865d09850566116841701f6056406d87e1110a4fe2388c357000a14042b085051926157c646899318fe08b442e8259299e39f420b8cd90aaa16d426180db0cba37b434a8d7102b2046c59a8711074a1ce41eb8e9318b2146c2b18e9b07f91c4610482110aa207ba34ac25906ea46da2dac259299e39f400281550a5303d407d93bf1ae1096675182591c9214a422e8a7f0b6a1a3e2418e708b6b16d424b8e928b6b10642b0855f0a2e16d473e45298a5239c412c94de8a53343c12c8e490a523a4c22a80051d1229fc0b18517260d14a612c80dc897f15842af84d12532007c2c9923685fb1b8c94d425984b200dc6b880351a863a8c17e8e0d064e540c62b42fd806209c468742599d4616ac002875d0ed648ac41a883f1076217440488a9097e206c329825901f6130c347867b0652046c1958e0d1c561a5417e852909fa14043708ca085fb1dbc10d877f0ef61c4474e8b190b6e0b046a1824904e2099c00b8d0f1b420b7c0778a6105f91a567518e930a721c5459c8ae31d3914a671586ef0e160014915883510ba130c09c883f0f82104466c85550abe14dc2a98cad059a07a47388d430a520244641899d017611b406d87950fd208a43ea84350d2a4c02656c523034239c4a7484910926372474e842b1a8521bea748dc88a5308b42b6887d10f21f3c43787a702e214a404a80e701751a3e0028ea31036194c2d5922b106a217412c80fb098605546564495a55a1b0a166d4e90922124c6e48e9d1a860a961548d9084b30a946b88ea31036194c25f85ab245620ec43a883510ba473c420800502aa0da433b8dfd1d26145c28d8e7129d2372412c84950a91096600285052806))) (q (ReplayFast.packedGroup 6 0x195428f86af0d621fa42ff846d1116219c37984e509ce015421b46f38ac2322429d8b328c0b15842e385c51a9e4af46b1451f8caa082433d870b0e3214e429e8d5d1692030414e93f307c509666bc8d6d000a1d743b5825888df35e4002875d0ed6115412ccd6b0dc21acc07ec999194214ec59e4011833e096400880fd08aa1d743b586e10eca1d742af8c9b194214e465484990e7903f612c819f002203f4a6984550ac2157c23789931d2111be00287650eba157c3598e790a2e126439e8b451d1903f60028e7508de03f435a86b31c0239ac23bc187253511be3ae876b08aa1b8207ec0fd08aa39aa07ed4d31cce15842208e5501cf136c649401184b2067c058800508de534c00884110b4a00d407e80e71cce39d4329922b106a04043f4823f1b7a138425541018ac2171c2e28d93257a3952073c035000a169420894d30ac2155404886f319a63a04080842901ce20d441f88371082473c8f287b50f82476c23c847701da14743028e57257a36542e3804f28b20954a0285e50bc61a4c31d81370d62147a302c5c500a212b430284388de700d4671884924550406a6986f281fb09640cf846f00220014a6980fd1cce02442fd8e7f02021bce2318d048203534c07781008c0b179403c86af0d6251349f54101806a1694915883f0f8202ec0e394bf1c3d039e2d2804b01cd03f62bf8259033e11bc0088035000a16942aa922b106a20fc420885d0f821e846688e751136340c30284c5001e003407e81010de618f40768a3d01cf039ca444a3da6fa12ca076c035037e03b405d46f3a8ea2b72302ccd1006a1694915883723b620d48e788410aee15842aa86f30a361814a3a8e55257a364c027945904aa50142f294890bc61a4c31d81370d62039c07691f28c0b1bcc01a85a5245620d442e8841107e16042088a7f097628f406d808f0c0929fe53f8add8892395251ec561097628f40098e55009e4af46c946058162181244dc46308dd181631e84ab0c3618123e9c7d3113529fe2bf8577293d28f625d84350f291e860cf85fb0c061e8475384e11ba1213600b82988f43067c12c846f002200d400285a5245620d442e883723b615dc2f286030bf6001435a87a1030e38442708db08f4315fc28b84c501ea02c4104821124c207c4a5f84aa8023534c0028e3b1ca238fc2d1865314ce28f428b841519c621343d287a10fca00442624a678ac2171c2e28a619b1a4af471b4a3d8bf6180c72684e11b7111be12c819f000a1d743b586e108de38ec7288e410d66266428b94d31c7d26662af8c9a8a3f147c28e91f293134af4234446f8ed6067c3ae86e104b2001423789890d6a1acc703899904e234240278d09000a16944cec0ef291126662b08d99257a28f24c4c0350b4a48ac41b91db131249ca40dc5611b324af472c446f800a11bc2e385c510dd11be0028e91006a1694915883523ca39d440d883723b620fc3da8841082215842af92730d7238544cc884b0b26267420f9235086237cc12087e908de36a451ec26d08d111be218855f0dd611bc27f850308da2b740c18468933b473c002886f1cca48dc22680491aae345a4ccce910ac2157c4c9ce810a2e325c27f8c8c931300d42d2855f0af2171c2e2886f2456326c650883b0a72535a437c5611b524af4732484b8ac2157ca60481b8ac2157c2bf865119c653047404259833e096401a802d1c8a1a3e22c8d0a84b33a64a698e7b0ca6001425e85a31cda024420a80b10eba15843b5855f0d1e12ac74a85fb08aa1b8474286b31926326c4d384bb09b61f9c12c80128d1f1a3c24c8e448d1f206ca698e7b0ca612f42d18e6d082a48ac41a87e90c061a3a40dc23f0d1f3714270c5b7056e4c8225ec5610b8e1714166cd9d257a396a12cc8431cb5067e05880050d1e096427082cd1c8a12ac01a85a5012248ac41a91e5097a11e4301819e897b206c2d980050b4a533c73d84150ac2212c4cb8c7f08da21bc08184bd1bd21fa433285bf0d0e18ac2ce486f90ba533c73d875d0ed61e5426188430cba396c6f4805100ae46dc9d88d0b1b3a118c1a186e8909712ec3ca88431cb6136c0288e8508c6342a421c561257a3674226804f1a15206e11f819f833e37123f1c035018214a63e0935c859b02c425584e10122533c29485171c7e169401a922b107e1f0416680c10372071c29e8e1f0e6e53c234ac60d0c6914a605884ab09c20244a6785291c7e169401a922b106a479423c8603033e36fa294c0b109560824108855f0a5252fc0f88e19038e2cda294c55f1902325c05884ab0b66186c27080910ce6082410885550b4a00d49158835107e20ec8f2885d0f8221d467185290afe180426280fd02021a5459b8547017607c4385877d01b208c41d2871d0d0e23543328ccd03fd1a5605884ab059a1a52270d4cf1cce38ec2d28035245620d442e84e11ce616cc40d8dcf1bc219943f18686903739b4a678e671ce600d42d2922b106a105c2b0851b0a32206c6478c83133a12e425d80db108639ac2248e550b8a10d43f487950c7a023c302c4b3104e1812421cc830ac2323c668855509be136c72a84b1089a216c52c8d0301da1f8240dce6d0162082410885390a761f8c59f94bf03e11f8e319932289c302c497f4259a99e00143b2875d0ac2157c24c845508b2110412c8e671cd639b41668e5509b6) (q (ReplayFast.packedGroup 6 0x2ea465f82e717ed06fe6b680ed1aea13946bc87150eca1d7439e81bf1aea00143b7821b0eba08243258bb314ea0bbc1728c7b18022e147f344e5800e346c55981bf9ada03b46ba80071a3600143b7876504361d7410482bf056a35743a182dd08161c6c3258c7b18020ba453a40ed800e2c6469384991a5d001e0038487000e001427280ed037e03b400394e91aa613946b685b51af21bcc2418d60837f53a46a985a10916358401a81be8b6b139407685bb000e53a46a985fd0552001430285a10906358401a85b5119e1944a1f45818a7a159e29f8c9681db1394003848501d906fe91585fd0552023c01a81be8a3f4d5c93940ed890600142d094e90ace03b46e28db90822534c6df8427107620dc45491db0a3e194c17e451f800a191c93942fd8e2a19ea076c2a9047e120c00285a129d2534c2c086470a3e38fc20b82fd113a03b228fc0050906534c2c086470b4216d4328851f1d0219742158df307060b8228fc5bb0a3e1a1a323d4e9000a1dcc3b7821b042e1dac2af85bf0b8e171443785bb0a3e1a1c2cb86650902007491b8d8f05ba499a2dac4110bfa08fc2da45818bfa08fc2d0858108221bcc25e8e7b0ca616d690d84268b0317f4154823f0b4238fc53386471c89159e24180050b4253a4356856729a616d42c08db91c7e299c7228e51047e0aa42fe8647882e1c5432987968b031684a74846b006a48ac41f88390f82487c2c08dc51ba21ad46d88187055e157c2c185f50902023401180c1037249822dac51f0d05160601a82a90f4216d42fe82a9011e00d42d085550abe233c2c0922b0e261c3c3468835107e20e48ef87c1243e49ac13f8d9128aa188c1f3853d0a7e035c3238c8b26064ca22dac5b51d311e86154803529a61bcc73d86530b01159ea7480050ace1acc6e18e411d0a1bce20894ef19cd159ea7480050ace370c7208e91055200d42dac5fd0d5a168446785810e1619449264567800a1ae42d094e90ace16d46dc8db12402099c41b8d7d23b617fe2e392188b6b4c8c14e85bb000a1ab4342821b29d21dbc16e8773042e1dac2af85930ca2165c3328481003a499c91b85b5006a16022dac5a11c6e299c6c684130596236a2c0c5fd047e1684208922b106a20e43f4921f0bba188a2b3c5a11ca2374401a922b055217f441c921f244d13960038005042e08242af8d75008613942cf85a50b463934753848b0a3e1a1c34185970902008c095837f011614440ca451fa6461d943ae874307b22c5c09444e5800e139401a851e8a930b2c40244e5800a001c272922b0a3f120c72644e5890620dc8ed883f0f8235d4021846f29d237342af8e4d0bca1ab42728ea70b764c8c342829d0b2e364424081b90a3b008c09644e58d5a147435a8e8d08ee3842237c5610b8e171409e42fd8bfa477c3f4926b0cba194c1c18ddd29ca394212cc331101e20820cfc53b198503b67268db90bfa489a008c55f0aa606e4060400982120492003c01101da067c24e8005006a534c2a48007092e38fa003c4970b4200d40048003000e158471d8a670bf6192c1579227113a47943f48479097232420cfc01101da001412c846f0ce6139428f819f1d1a0bf42a4c4971c990bf62d1922b106e476c28e419f9ce6024417e8d1301de067ca2842fd8eba1dac138818505f9147e02194d31cfe194c2d1855f053a0aac71781e7049216f4726922b107620dc45491db0a3a3a349ba85531c221c2c8d8451d8ac21acc93994230b8e04f2272c49d002111d661982ed178d11be00880ed04b21274002875d04121dac7398ea7012204ec9918e2f08160a7424b8e4d086a344c23182711d1a384437483f70d72318221ac5a501de4d9212cc0ed0022001421a94d308de11d4325825888eb17ec04885a1055e489c45287bf2932030407781b91a0a022c09442598bf6024420a85a10ac2157c157922704b2227445291e50f7e11e406081b90aa61c2c91589a1192212e43cb849714cd11be3ae82091cea192c09d840b1c3a317c1fb8e0104e2340c0778a5a886b00142d0801101da534c15784351cce040420b86530c96125c71d8b9b2456268441a88390fd2487c2fe86251b7a1c5c1598e1c886b00142d094d304b2125c2fd8415000a16849158e3f14ce194c3259227113a26843f442598bf602440dfc55f107e20e43e0921f0182189c0dc9434833f1584028804f027b398c95e8da48277079c2af94da81ff183414c40ed8022359424b8d61006a00142d2922b1072487c24e8d750bf651fa008c0b1000a158410482110aaa067c0088d6d1aca33240f68d79082a02442d1846f1ac200d49158835107e20dc8e791e50f6a1f048ed825909fa181427284790b0217fc30080ff1ac64af42288d4f19c2013c076879524e601e412b813b0d5e1ad435887d302d903fe6bc8d6d1ac2168c01a922b106a479404880b1041208440f684fd09ca11e430085ff0b0211d43028841082a12bc09e80ff087201442318ce081ff168c01a922b106a10d407f8794827b35b40588209042207b42af8b370b6a152207fc13d0c0a168c01a922b106e476c41d8875199215842aa855f1ace107c91a8d5501fe06fc3489272837f139c43488650fc222240df85670a85139630285a3006a48ac41d88a9107e1f0441a88410122105466485610aaa157c28b851d1ace107c91a8d550482) (ReplayFast.packedGroup 6 0x16fc3b2875d0422199402683a502022c64559846f056a102c1d0864b158a0e9c55e4101805e1c3c0e0811f04ce1f146c785850fa501362e385c5168221244c980fb0096058c017857b0afa16fc2b08101257a48dc3e9804d1b12012400f87ab0e1e1e5418a808f072235f2080c76f0436363c70d834306260c4400f839105ba0992026c5c70b8a2d0442480fb0096058c017857b0afa16fc2b092bd246e1f4c6c48049003e1eac3da8795062a20fc1c884291afa299c04d848f0201012e2ed80e70b8a171c0df886f103611545338031129a170c2b985790aaa0c8c9158835107e21743e487b501aa2d04424804b01f60132025c5c70b8a06fc437832301aa2d04424881b08aa299c0188573245620d442e8579022e13140af85c50b8e206c22a8a67037e21bc08b804b129a055c2aa85c30af200c42b9922b106a217419180d51682212426184e910d21f84432883723b6170428d85230a4a12f4080888909221ac423786490bcd03562b0889a809700c42b9922b106a15ec2be804b0f2a0354a4441bf8b8a171c40d8999037e181436d845514ce00c44a685c30ae615e42b08555299e144c424815501f648ac53fc835107e21743e487b5009b130c262811f033a01f403c8223009a012c65784e89333176c07385c50b8e1dcc0368115253e05842e285c7133221bc40d845514ce00c44a685730af615f42af94cf2536212435680fb24562b4c5658ad1106a20fc41b80db0f921ed48ed811f00f2179c0ce853b009a1e1c46849998bb60ca407349938bb6039a4a6c561199e4af466548cf8b0a1f12458c839243e187a44dcddf257a3602424c5611b2a4af472b47d3a46e012403c47a18ac233fc95e8ce48ee715846ff92bd1b091c3e2b094c28bff473c3d54477807e04aa1fdc23f053e0b2c0cb43f981420a5a0dfc6db08ed03b66938d2e81cf03b424f80ed000e346c1fc8d4b000a1c3c69985c50bfe06fc6a385a129a634e43ae85610ed60fec0f393750dc234f435980e687f7351c6a58773298a534c69c84170eca1d74695873f2516348ca748d370bf60ab44d5879687f31c3c69985ff037e351ca698d39198e00143b7821b0eba158410485550abe4c8c09d82671a56102c16f82c70c96317c52d94e907f20fec1748d3717c22fbc5fa85230a42138a387c5ff037e351c002876f04361d742b08209257a1c3c6a5813b08160b7c3258c5f14b60ba45f3470f8ac24af468f85a129a634e420b94c50e1e22c43b9867b0d5a1acc23b8d3c8ee7157c38587170aa6079c695470f8b8e08f42d087a08bff001410b875d0ed634a42ff83531a3e1c3c3718d4b0d6a1dca3d0c7e9033e17ec69194e91a6d1dce3878d4b0086306c19c8d25021204b40f383271a551c3e09d91b71a560c64692462190821baa2ffc561257a34cc69481bf1a8e00143ae82091fce09a432585c50b42534c69c841719ba014490c888f108210e42ff819f1a46317c52d94e907ee0bbc69b8d2b0bf60acc4a687e88bff534c69c855f097232620dfcd27094634ba0cfc23f0b42512a076c007000a1d943ae8561042203b40df819f0e161cf43a185bb26460acc928829d24fe348c6a394e50bfa16843258d250c42227444f91cf23b617fc694870f1a3e4af4a3e8d328e1f171c165833904a517fe2d0925104ce17fc68f419f837e03b400380050ede1d9410d875d041208442af819f0ee6212444d88cf056a102c16e83a10e1e1e84a7282670fa63a546d28e2f1b9a37c41658385179614e45e647d384221d941d0821b0ede0b743e98de91c4e37146ce88db8c960e141658bce8fa7086c3b782dd0abe1c6c6c487d31b69233e021875d041249d43d0840b0e1d226e3b7876504361d7410882bf03c6494413382df07c60f842c5858d25d60db49308c1100464b6a424c0050ede086c2af8d3f1a8e1c5438d8d4b1a564c8c159826705ba348c68f87d38596192c5fa853917f11dce002876f0436085c3b5877306a61f4c69f8d471a52347c38a871b1a9634ac99191b70566349416e8d2306720b2c3258bc08fa71dac3ae87d311361ba442481851097034409447d380861d74104927510961d7410487d291371d7410482bf1fce1c3c34187a09097102438787a19d4e1e8474c48498ee609da3d0c71b1c651dce3d086830eba4c8c2dd876b0dd21a1c2c986650a22010c3b9876f0436085c10482110ed604a4095801f24ce0b7415a939e8f431e843ae82091a963a9c74c871b1c660afc3e9c1e31fce0f8a3d0c75d04123f9c387c7a10e2a1c646a3870f1c5d1e8669f8e950e2e389c387c2bf03c60f8a346c3130745067e0df80ed000e00143b2875d041208440cf870f0d1a34fc74a82bf056a192c2058e27074231ec1d38c508e1f1dbc10d875d0412157c65f864b1a8e0afc15a840b05ba53e4638468d994e192c6a3848929a616d2323c36509cb05b493883fc833f1d7402180050ed649d40cf86e304121d747f38ca70c963a9c70886b5176a0bc463e419f8ede086c133932105be167c2c5858d0b7a09c4425819f1d2a36747228d0b0c96013c5d98c0105ca52220cfc21b0ede0b7c2af864709ca067c3258d47091216d20cfc19f169d191e10d876f05be157c272864729d212040518d471a46192c1518bb28c8f1d7410484ab0b6a078c325840b176629d41778c7a8b6b39cc28b8e7e89cb))))) (q (q (q (ReplayFast.packedGroup 6 0x310a246c5610abe136c6464473893610e2236c4db283910e604a804d0862176c2348269002106fe332868083171444342409588aa176c07385bb012a533c008804d1c7e03ec1348cfb005e099c6fd816128ba1ec43e3811f064a38649288d2f038606fc722413da96e2ce204ac095031600442ed80e7027a09a41928cf6827b00c402685a5291e517204ac18b06ae10e404a804d0b4a004402585db01ce09a401b80fb245620fc41b87c90f6a476ca2e85e519ba1ab4924813d03860da408f418b812a01342d280110bb6062c0738269006e3374915883f106e1ed48ed846c83170044239818b009616942ed8007006648ac41b91db0bca1ab408a806d253e4a6a239c267002111b602585e50d5a51ac0aa929a8873025402685a5299e13f433980110096176c69c8007006648ac41a883f106e21043da91db08da17942f1878104d23414028946b08724fac9e88863117511b62ed8007006601342d2922b107e1ed4008803328ba09a46824095812a01342d280110bb6039c01b922b107e1ed413382691632344ca2e8e10837b1e0c96a418b84d233c204ac5a50096176c0738037245620dc8ed921880ab079409440118bb6039c0088da900aa194404a86ad017716ec3424095895a36342d2804d0bb611b4915883723b6508a02ac4ad1b1a176c23685a52456123441f87c90abe015408f81b9012a02ec2a98d9c80ab01342568d8d0bb611b42d2922b106e476c02a8d9902aa4a6c356942281771c2c2568d8d0bb611b42d2922b106a00446d48839243e02546ce81bd0e721cd46c98d891b4a0efc8f74095802202546d44011809a12b46c685db08da1694915883b115220fc3da84a71b2a01546cc85610ca60ca40088d850e1619ec356851302aa062ca358ce48023012c2538d95095a36342d286530bb611b4915883510ba1234262883723b620fc3e087c900aa36642af832b1b1211cc6c985171b3a154c0dc81e9023e347c0aa809101764a6c00886ad097f0bcc2ef4473809a12b46c685db08da169491588350826012c2af94e91afa08fc0cf87e91b4a17d42db82c1277a1202152c39105660f820dec04d0826012ca7484911afa067c6d24095809a12b46c685db08da16949158839243e20fc3e087c9106a21748f284a71b2a12346658555054a12fc6c98517098213142bf865908f211cc04c84a11b4a025408f81bd09c61924389861e897f129c6ca84ad0bb6363423685a5245620d48f2885d107e1f0424482a58a6e12342af8d1f03860a942d984af1b2653a43058d7d0902364400b84b9853a0922257c5172942338a152cd1f1b4a12aca7482a51af912b602a84551b31129e2b0855f095912362b0855f01f603e46ca94cb1b0111b601b80e680ab11b46c9804d0ac2157c02a8d1f093e36742468d9509b6145c646448d8ac2157c2ed841f246a533c6c084a701cd01562468d8d0b4a01342ed846d1b26332c02585610aaa157c0038033245620d4420885d00aa3654256c41f246a533c6c084a7864636a202ac0fb09b6323c6468c7f0872130c2918521095e12b402a865714aa3244118878723e51236246849b1a3d123627e8217041208442ed80b1000e045424b8d9d03da11640e18ce5031e058c53e446d890a176c2448d1f000e3674a748d7d090636342d280372456122441f8d1f0f82070c1508d90837f06fc2d0849d1c9910a62dd8d48837f33ec0178115253e37ec94d81610d5a4a1209ece091a160356017945c80bf09048fd404d809a16940df85a310de168409e85db01ce129c22084a30e1e123472d8e55299e53d4424404d80be176c02680d508aa039c08a87a1042e0824108881b031e058c24b849b03da310c72d40d580be176c02681bf08d2104402687a1085220dc8ed804b0ac20354236851281ab013402f8d8f0bb6039c08a8267253d017e2ed80e700be21bc2dd84bf1092105c02687a1005e012c22081bf085220d441f88370f921ed48ed80d509724a6c0aa86850b261f4a25cc04b08db1ab493940d5882e03543d0802f022a253410b8561041215542af881b031e058c5678ad315962b4448c811f0972137c06d87e9033a089c236863d1479017e25f88490836017c2ed80e701aa01343d0802f129a155420b84d70d5a1acc357881b2536055422181bf14fe10a226bc41b00be19cc2b092bd009a1e84025875d0ed6176c26b86e10bca225c41e8429088606fa26bc04b0bca321c650855f1936269c02687a10096223c44b88950fd220f4454846d085219ec6c981bf0a72122c6ce413d8ac204f225ec49b08d111be1e88740837f15845304157821204b206ac0fb01f2055c424866f01a90136226804c82af15842af80f501f6135c4244101822a039a02fc5610abe194c32a8849246a0352025c5bf0b8e171402587a100be171c2e2804b0f4201361348d8e8097012c2e285c70af615f42df804d01aa04046c79237002a01244c9802f0646058c18f80f910de1f4c6c485bb0f560924928879505661c3c0478d7c8203171c2e2804d01aa040413387728203176c18d80e6809b012c27e806d0b8a171c10b875d04121dac2ed804d0ee6065437481670d722b5a026c04b09fa01b42e285c7042e1d74104876b0bb6264c08a8163031e013443786e10d662b5a026c04b09fa01b41048217132604540c785c70b8a2d0442480fb02c6) (q (ReplayFast.packedGroup 6 0x2be45c08d21112a34dc69cc3b71a4d34de2ed8b8d17164f6c33b8463232134863b18d21076e0bac1da8b6115fa0b4c9e14d218b1616243b18b8d07862bcc9e18d1f85a619125c0cd1f076e0e9c5c04d1f96ee0ebc5c64d0fa2a6439435a8bb117160bac1b2835916be2a645b9825b25b93396086831299a300c4027948b16fb17fc03b48cb8aee510a402c5c70f53178c4478897239e20f48f1922a8c3f1ea440282af055a0a8c2cf85bd0b76099c13888cb093e187a465cf7d1e96333c757461f8c96162c2cf848911962df477e912f2252449483e87150bf6028430f8297113a0b248e7948a96fb192c2c5859f199e3c045be8ed50bf6028430f8297113a229416491cf107a478c91d48cba0863b2c668904714fe17ec45848058f520d5c2cf87630eb616f42dd826704e21cfc40282ab19aa337c24f88ca99bf3e4c7a88d1f1d6933561e083bf07662d3c9608c7a9197167c1ab85bd04e2201414f87630eb616ec39f824704ce0bc417982e7119633548b491710e321634190832b218a401c608836d14a133562c5859f1a3e3b6c050857919aa34843f84cd58b8e163c2c487630ed21abc129804900ae0cdc0148f15035a10fc224839f02961e6c27b48cb8b3e41ac768905520c61c6453f8031107620dca6388a923b6416446584490d66417a402cce522591ea640287a90c962be2669c035195b529c9154af98ec61d6c2dd873f15f11ea665688050ec61d6c2de85bb04ce09c439f87a9090a334c82a8f931e264564077802d009e526a669c4850b1a167c66a8ccf19a63ad47978f19006a0244687883f19be1f045d983c30181343e2cf8c1e99bf171c41a883f239e1f0405e82ed04a60cdc60883211dc9333e2e38cce99ab3d4482d84351da11ea62c6858b0b1219141648cd50f523e4c789916922e203bc38c8a108f53171c66f8a7f0f52522a66fc58d0b3e334c75a8f2f0642307c77288351822473c19b825299ab41ac8318d0f0e322eca656c8050ec61d6c24f849b0e8633543258bb30e2e1c6c2dd826704e245ac8328cad1e5133563b1875b093e1d0c402858d0b76099c1388af90936127c6878d371a3e3354797832b06423b1466f8ee49a6f45a48b8871906560c848038cdf218934ce5c68d2785ea284268fc04f006229fc41a883f239e1ed4a4582ed00ed343e83590630e320cac1908fbf2062337e5088c1105ea0db45c6480599be343c32587630eb616f42dd826704e21cfc5d98805090a347c7578efd1e0200d4a584d1f9a3e348e0778a0c9a3f3df47c0803129612016325858b0b1233445be85c7009e19141648255100a1fc4077883d14fe3df2687c5bd1a1d337e3b1875b093e126c24487431a1e192c66f8bb29a37171c2f14cdf8b1616ec133827116fa33442e3804f1a36337c0508297059209543f887ef107a487c53f94430bf6449268dc5c7059617f412a92252885343e1ab859f225a09c4672d1ed1e16171c53f804f106a20dca4491cf23b63324a4586af1e16015c226913699bf420438a908699b317eca764cd59e5e1c647934435812210d2669cf2f06563b12668d04b0e2a41425becf0d0e2a3c1a57ccbb316fa0edc1e18b89237e2be2656ca7f0b8e32fa5becbb316fa32b41d492c11711333e0188ccd94fe332e0278835107e20dc8e787b523b6355a664c2ed0bc5331e4418cbfa6ae36ea657c2d3052932b657c93ef176510d601a8434993716949ac4c8b8a0651ba644d26f2819321e2ad93ae990308b49994169845a05a246cc59b11b1264e350899285fb169c17e4c7f8a6e53d263ec53927a50d26032834898e31dec9eb4c65844e4fb23ecc3af0fb11f162e587c48c93089c32444a78a76129a21cc4ff0871315e2d292ca983f00d49154bf78b5247ba5fac3eb28592f2e29d93de94c3038c8d0470f855229820a6c14d0e1d2ea60a294aa970b1a84a074b4987624fea599c3cf26712bbe2a68aee962f089c98944278822109a0cbc23f032d21663c5885895bb157c8e0401180223682565c3dd07c606a41d14a7f8b4a220a533c5bd24a1298604785fd04fd28f62d5922a934f4bdc14949998086079c09649938b36471c014843d09f125368f3812c923b1aa49ca4919846e4fda44dc693067d22562d8827690df0a0ca5948698142027416e4863835614c240dc70110352126105820303d9206e0d584c70a9a14c23e9c60f09011f1630385ad0b391e863b887690ac2053c27c871380c60872387c26106a51ac606c84b08d5f171c12a4659a64e0c5232bc4e7258e4e12324c53b0ad918f648e859c891b13fc2464605964a046c55f45c3845208b4537457d86060cc22bdc0d90c7212d22bcc0a1053115ce3ad87630e7915563c686e08a4b1e44a5644e9846e102226bd1c30319129e0ce84a68983089c0e644ad84624fe2253c227039d12363c193d088e739d4a748dd088731e0c116933d27d5025604a8439299e11cc2468d3d1cf2125c2ed80071d0a53d42418e6a891b10e4a67848d094e125c73d44a78bb60404026843909b6125c2ed80e7012a12340088269042e1584104818f1a16058c567448d809a11cc21c85db094e136c29b8561041208442568b3503da0454003848d0a2e120c69b44ad89b61584246853b191d129e29b84730872533c04a82090422176c69c8007022a07b422c8115042e08240c78d0502c6) (ReplayFast.packedGroup 6 0x226c11e811706460c0c3f98ea1082248ac44388350bf2477c3ca827d011a429c06983c90531383627e86c30d262da26fec0a105b1078610281e10d9a0b626f6c11b27fd378654582f51399377e1e583149b9305b46b1c1f90391213e427843499b3141466f484f8c962e6a21ac5b10b76187c3ad8769086a213c371911f19b22ec41b3836917124bac54b4cd9909e16c42dd91970ed21d6c3718247223e163466c8fb11ac63f9c97582031bbe0d4c1348dc91e5603bc1b489cc9bbf0c7419490d3182240826b1cd6306ce2e0a66cd11f0ed21d6c371919719b24bac6c98dde99b3465c66c8d629bbf0ca4810484f909e2e6a6d2d1e70249213e2d882711e56099c833804f048e16ec427858d0b3e36944ce8fb09b4b465c57c837906da364c8108ce50646434a672c31106260f246c74cd98ec61d6c33b8cd8886b10d45cd4873a56e21cc42c4cdf8f164c7442c4601a50201da21ac61f0c0210d266ac7630eb6096c66a8cde886b16c42dd87690eb61b8c2de8ce515f23f9c9758203086a09a41a98ddf27b636926efca9916e60d6c879903f1ef2373601a8dbf8b8e326a21ac75b0b7a16ec2d88ce515f24bac3b486e3112a36fc21a8dc89aef0144a444435890a35dc35a90f31df23de421a91069b93283c5af8a9904b62dcc1ad8ef901de3de26dfc5bd0b76339444a8af90eb63f9c11b82010b1a162c2c4857307c219143b1825b05a60e8c25583130f36008c9fe87d29b4b118c2118da18d6a46426bbd1711f6a3cbc21a91849ac72e2c699c2f5141d33962d885bb0ed21d6c371858b0b12010467282691a663f9c69bc20503c21b3416c86449a671d8c3ad8d0f1a661cf40f491989a6734cc6bb91231a6e0bd41b38a0e99cb1d6c2dd80410b1a162c2c4889519ca3f9c10081e101a6008c6b183131b33096c3224d6380821b342dd87630eb60e8c66a83e099cb1d8c3ad8d0f04b60b4c66f873d03d2034c1ed8023013e1a3266fc2d30ec61dbc3ad876907ba0f8c0d481e119ca0b5a300c61f15f2358c1b6837906f60ffc138826706ae180261fca0516ff0bb45ac4b5f941e1bde1768b5e8c0316f44028a05151e337c5cc8b6901de4f222c3c6010dee161a402c3f5074a283c54c8b73172230fc09b855d07ae0f2c57d880516fd30fe61f8bb49ac7187c57c837b07fe0fd46b14d95973e19dc5ce4d6384e2099c1d2849f0b7615cc6b18b9f0cee30fa6c9c1e3024a363e01180d29aef35dc33b8a0e9ac716ec2de859f22e241ac6678f2e91af088446b4ce599ca0e8a687cd0f05da0bac5004d0f96ae0bd44fd4cd99a66335624f873c95f333645c14805823603aa30fc61f100a2be468782ad0eb6101c3b187690b7616c439f86e322a2438c66a8d631a9133562038cd49a1f187c4028af91a1d125624a85709afb05446b8c25b06a534e612d8ba89a1f1d6c20387630ed216ec2d8873f0dc634e45c48bb31762343c1fb87172241343e2dd8d0e9a731d6c2038d330eb616ec3b485b10dc635c4203871b0e2e464c89083f7171634e4796836906ba09a45458ba916c935c62d8840721c635c45c68367176935c62dd85b10b7a35c46bbc2f5170535c68a887152296127c7c38485227644ac01a94990f82350e41f842695f316ec57c4d2186f61a0a061c7bb0fdd02fe34986c28007030c00180be95f31d8c3ad873f0b1a162c2cf85bd0b62099c1388af9055e0ab41518f8722a244ac8268f09210600c402780a10af2348466a8d4318f60bbca434d43855a0abc7c38715093e452a66ac2f105e618745284af98ec61d6c39f835719aa2be43268d430e2e0c84699837b06f2102c1b68bb515362ebc10f8b750a0a04dc98d889a9a8719343ad8d431a660dec1bc840b06da2ed454d8baf043e2dd428293e11aa74ab42b84d4384e216c47968cd50eb61c6c8c98d432582127c7d980ef1ae1350e79683b71a73127c7d980ef1401335613885b10b7a3c2489580311a7228440778cd51f0d34e68a88715140a452c077849f1f0d336617a8a0499ab122466c913a900b187c40285bb19aa16c48cb8327223d335630f8cd5100934863b1875b08164b041b6820101a64b9c1cf409381261b0a455c64f0d8622fc4554cd58ec61d6c39f85b1048e465c69c82ab053e33547d890a505e20bcc69092c10d9934e62d882711e56091c133858d15f2354c69c8d429aa71d6c20592c11aa61b347d880ef142235c61e189e49aa7081410090670ec60b6485283a105962d541d78b609a872e3419583210cee40848698b8b06ea30425eec87f115a193a402c5b1229d187e2dd8bdd0c3e350c3b1875b0e7e176c3b4875b0dc60a8c15682af0c96101c12388051aa6358e177836714e5355e2f38897107a29fa6a9c58f0b1631e46a4836906ba3e2c8438ac5181e02842bc92e9029a4cea402c5bd05460ab4157864b0b16167c86c8f6920de028414b82c905a6201481a4d4998f619dc63c4d438b76350a5aec2e916b9350e325875b080e2e242ed87630ed21cfc3718bb317622be4687c67706ce439a5eec5bb1a1e187c3ad87630e7e101c5ee8cd505e20bcc690c3c114a12f762ed87690eb61b8c203858f0b1a1d8c8a990e50d6a091c18e8329217e3ffc08482e10626053401481b107420a3c5ee8c7905c62ffa5eec2f105ce2f72687c61f0bb61da43ad85bb0dc61d8c39f84071a1e))) (q (ReplayFast.packedGroup 6 0x1a4c1b186c297bb1e1c5ee8570a23b14145ce4f1f9e3e192c79050d38e361c5c88e50cb876a21ca26bc58f09ad42fe165904723a2065a843c2cb032d42060a88352a0cb490c3415063860627fa828c35b1451411e2e494a4896b209c25a4afb95f6280a733c10f1ccd40c62ff948a9e2f08941de88ae9d9f120c24b853283ef451c78581631ffd05ce29b874282df05cc0fb816e995f07e40e64c7183ce12aa30fc53f162e488c63841d18a7e2c5c90681d082e331ec6398b2b186605263be87d881334af491782d880e3187c0388171195e052404c4ce58a6a154a0a4c75b1fce080c97587690b7616c401e82690dc60d4c0a481e1089a118c21184f919ca50ec69bc2f319490c1e2808cb483c328d41798ee282931d6c7f3858b0b1234da04cc07103c2187c0b88caf0b621da43ad85bb0dc609a401e82e30132052478b8e271d9e3a720a4c58f0b1a1da443b8353060e05241a74f179e2e0bc41798d4d1f230d7451441e18c3e01c40b881e1195d3b666528c5f06c230626a6c2f105e6293a0f0c5b10ed21d6c2dd86e304d200e4171809903c23e446a6858f0b163b649b44f918b7609a417185b10ed21d6c371808b089a00e42c7876908c6108c7c8821309f23e027c8c1e101321dc43b782d9043a02848e38f81a3760bcc5424ecf99ca118c2114ce59b324f6c35982af1eed33563c28ece995f05c4038861f0eb633547c08fe7040608e42d888950eb61da42dd86e3195e33947c88ee304b639bc1b4901197fe0b945394f9185e60b9c51a825b14460da44e74a35946a0da41ae89d0946b28d41ad89e0995f162c2c487710ed20b4c7c88caea00b192c7bb4f818be222543ad87690b761b8c7c04f91872253ec14b4f8185c6096c1698e2719ca3c5e78b82ef286d3c5e63c835d181d33966728f79054241e26cccf7b055e448a672c2af05463d5266ac1710c3e335444a875b1fce08dc100858d0b1616243b185bb00823a8424f857307c20e8c6cc8ce49e23279c08d89ce9dc73b8c1b4835d15693b8e613835b15d533560b8861f112a16342c585890b76335432242e385c60bc417982e7142d3b6618385789d9f08ac9794ea398020b9453a41d9813e0762750c57907921b3274eca7305de31e274dc22d18f93a4e2a5873c9d1306d41d14e7da46601f2738c80d102937f60708dfc8e8f171ca4587470bc51fce3c2822b0fe539561158e1b87fa350436146dd827204dc61041719c36296c0388e1b0b6205c42dd86dd01ed2a1665288bb95aa141464f46dd86da1d6c97587690dc20d5c36e41718c3e01c470d8357074a1d6c27e8171117629b45398805149a4bac1b68e549177187c1d280711c3605c417788ba8f3b19dc3ce48bb86ae1d6c62f92eb06da1b7665286dd15a91e7654285708dbb327c0d1ce2b183105c627e835706f603dc53688051499047633b8ca681ef0bbc62f4099841a1b7416c406f8cee1de406c855d04521afc46188bb0fa2209c0ff9415110e05b40b884b301ee0264377811b023a01bc0d1879c9cdf277c1728aa89ccf0e4c18a4307860e084c9cd43078ee21dbc3b4821d060e0d52732c2ef14b5397e116856b10fa1f3c0b6811b169a395e7158b129cab277c5198e2b845a38aa171ce6f149a0b8c5104e2b8a0a1a4c09b87831cad386e1ab80710eb6386c71592eb06da0bcc72a8e5994ba275c2828a589cab0bcc52e8e5513ad395e2b8887d1c931f3c40b88bf1c9139563c08a59045a15c443e87cf102e22fc51581370d26392644d816d06461afa715c0711c4f0bcc1788a469c370bcc178837b148d383628281bc9b270c0c44d4d718ef219dc35f4cfd8d2604dc8f94cd98f0608b42828570981b00546064b93a6ee20b20a4c1490629045e08b8b7306b22e2a545c36906ce2a2a5afca9509fe2a4257dc5050a062e82501ca99175a14045d149e5807e364a475d1d104a9211e3f888470dd5213e01894ec900b08cc66f4801905a205c9fa47f3a7ba50441fe46dd872e02a497b4541872e0a62038c071173510d67d980ef1e59091e1158cd880e3213c21a85b10b7616f430f875b0ed2193403886e315f23f9c1018239046e091c2a08a8f0c6e0da489090f10cee1b747bb84271072487c5fb9105090a15cc5088baf172614149cc46dd9b26127c7f5857302362bf22a0cb5f15322bec08d854106b635c45b9454182523faa08bc35d06ce2d92038c435109e187c57c836d06f20dec1ff824704e2099c1ab85b10b7616f440280711e5a3b3c5478f110b1a162c2cf85890cee045c7598427106a20ec41c91cf10ea487c5fb86271e2e15dc2fe8ed90c8a02b416484850fa6094c79285152792150208bcd9319ca3b0c1918ee280e30de40388a8e81b733f4915407186ae0ffc1bd837906da201412382670b16162406d8645059228142d885bb01de01bc0388fb31f223d3c33b8a3d106a473c12a857729d9036e2c6858b0b12364c67286450b621fcc2dd85bd0c6e0b2436e80db022d1fce078815f044227f47ec89e506060f244ff46dd82c6408c8028677006228f441c921f17ee12248084117a31e405c19190ca81b70fd432684fd1c1a230c3e888270fe623b447589fd05ee280c09b86dd100205b402791cf005e045c12a80db0b9212d23f9ce0d11861f4445d84fd00de01c45b488130b6216ec2c5859f07d21a4c09b86dd02da) (q (ReplayFast.packedGroup 6 0x322c61f806e991701bc3aa8e268347322c0d18ca4930f04dc3498e488347322c4c38ad506ae068a645c06f05e6297403782f3130e0d5c4eb8c3f85e638ac51549878eaa01bc71380f794b603dc03748fd80de01c447e926f187e261c64582f312de0d8c4914c8b91ea0d8c4734987930e01ba61fc9c505e6242a4c3c98712de38ac491498785e623d471588e691fb1d5493788fd130e0bbc48448fd85e20bcc47e4ba7844a0ed41fe4ba3846215c25d0c36721952e5609b857d06064bcc4054b918b26165c32247df839a1f7c93c4b8f826e1a4c994406f80de2e6a5b6c77d023614fc4a34b6b823647d25b3c36b278e19dc74f4af7845a4c0c9568af696af2d541d38b5696bb0ed45c14af9875a03aa57bc5050f062d72579c20108152bc622484fa952744745cc4a8d8ef22a32548c30310fa21e440b881d067a0b2c1c44a8d844e21da53cc6070c6921de1e18876929311248fe4947844215b443e887b0f9e482c657816c90ef14fc33b885ba6b215b242bcb490762066c987406f987e01bc5cd48559fda192c7f5485387862bca3e8d0190c96405a272c22b09c915ee413857a8e3b097403546bd86b2464a32dc137045a0d6c6f644e582360ed427245dd807e049a273c37f0eb61da4273452784b60dd413b44e78be64e6a259c6730d7d10e62808b94870f107c20d84f280df01bc57c40bf883e19bc2ce406f870e01bc5cc93f3046e08041bd875b25d6190432180710ec618dc3b48787017e2a349f089cd14f217cc91b86e90ce619f433184fd15364e649c6846b0bb902fe1bd875b0ed202fc27e86bc817f1d549e78b6906b64fcc11b821f0e3a4ffa037c3870eaa1d6c9758439152a2e3c5b78ba1175a2bec32d93cf14161d6c9758a950c6e08a43c0869307d2251c4a4806f175e490c57b811b191605b433c87d10966230c32580be88730e1c3aa875b25d618dc2ab878708722e8c54c8b9114062dcc09c822d07d21a5c2b8887d10f2219444384e7096e283c2ab87630c6e03649cc87a708d6149c0cc8535174d10e63c383870eaa1d6c97584390aae1d8c31b8a8d1512273454883e9027e1a4c11880d909fe15c49cc887d10f211ac43288870f4e139c2938199096e177629a8a9288731e1c1c387550eb64bac57d822d0ae221f445f85dd080e3f9c100823726aa0e94116857110f6482c3b1863716ce2dac4fe8af108724e6425b846b0a6a2db428b8523023607322eec7550eb60d5c7158787045a4f3c9ff857110fa22fc5b5869127a21b0c195864b0bb91d561b6937b04b621da1c3c38706f61d6c3b4850b0d7b17cc3744387973a1ab4038939f0ed235f43ad92eb27b24f2454a8b8f16de196c5058693026e0fa42ae87810ec61d6c31b80d9045215ec42a885310b6215c40b88bf116a1f843aa889b03320e1c1808b7b237e0e7c1e58af7074a2ebc938819d0d7a2e9432584c70a6214dc39153c9a7b21da46be875b25d644745478781045a15c443e8879117e21449ee93e526ab0d8c5aecb5d27924d5405f53e5a7ba0d5c71553dd93fa15ec5b353d997321364164922727b1447688e8a8ea7b31e043b48d7d0eb64bac5478b5d16d14e7e3b48d7d09b21d6c97586410c860b244a593dd0f0e4f7c9f093d9045a489c981887910a215ec9cf53e1922216729efc9510b394f7649f859c9297252c2ce53d9a4de24445ae893a9afb0db46be53d786c202fa9e9c71d151d4ebe8e384f88d8b198c34246c18d8a1d2c360539f91de16729cdc5110dd14e560d581eca6fb04244cc537981ca08729aec6770f064d729bbc22713d94d962a58532917b0c0c349832f117a202c0fc9360917b0cbc405880d103a22f41c687490d794d86409889aa6bb15a49acc87d10f622fc45a86bf0e9e49e2907c4f9241e13ca9a5c0a5052d4cf69bc833ea50b22fc45a9284848f0dac12352858cee4a1299dc817067d4ce62de85bb22e14cce0d5854d0a654ca68fa86bea63b0e4414a531b8796284298cc35706da1afc34989d0a6272efc1818bcca60f046c96953038a0a4c063c18570a5e7204c97952ff8046007c07252f3903a0cec165838a82bb07e40ae81cb241a15aa967d2cf0ad5231e08d83690a0a1e0c46393fe82a305441aa52d582360f0c58b853f10fa21ec3e7920b02d607e426052d387860742963d34b29714ade3c1867716c5320609f84e696c714fc58b83c327c922ae08d8b3a8e3b046c57a465b975a0d8c5b745dd8a0a08b4715857113fa21ec45a858715e246fc9218b6316ea19dc378871c8b0f08b42b8887b2416046c9ff8c8103f203bc0e444b3823603642ae8693026e0fa41b4878102da22ac03787cb0bba204c42887a7110e226c2598387033a196c2c352b3a56615ba94cc3710dc54a2e59c8e2b16214a1638e874f0d7d49ce4fa82e5161549c633b8baea46f1d6c3b4837b0dc5288e17382f3144548d617382f314252d6e91a82f305da2d6a91aca1f05ce282a913c847208d489608d8b3ca447277c1778ac4a4330c0494652178a7e0ef443948ab8f0222aa907c14b09a947be09b92fc918f07e446351ed826e226a8e6c78b25a621628e0c78316bb08b45ae51b18f0e15c28d0c13702d946663c385688683205c1a05193876a20125aed3dd0a0a4c6a506c2e31a1e28345ae8b8880e316dc0385185877e2caa89bc501192144a6300947aa24b) (ReplayFast.packedGroup 6 0xa7431b8227298e167452285f50ae22f7443e8879117e214435d92ef0cf219dc33a84330f2d05ce5ff82730bb603ac0b982c317b2022c4aa87690d821434732925b032610f401f810b019200a25b3d2d314a11b0604589550ed22fbc360814d028a2d9c5b5c0c5260a4a4a5b3d4a709fe1a4436188c5106246745238a29974e1f1617589e68d832fbc27f80d10d8105ce1398769145205344aa80eb17b205cca6387c482e72a845ff8a2904e6176c075876902e62d9c50b8a4d0a0a1a4409c8b6a82e7529c2ed876902e61a445b3ca4904d642020b9c22d0a0a1d8c3ad86c31caa2d9c46183a5287621c40b94a2995422ffc0758bd9294e176c51482c3294128a67158a28a94308b428287630eb6528434994c1130e2d9c1d2887d287605ce0b9856ca98f032406788d8a98b044426a54ada95a293c1b489d4a95b0d941b389e0a76752b46074f91a7663e4452753b386ce4eca5b5c0d116d51c36443870d0d75530e5958b0385da2c0a5efcc7b05da2f7aa60c69306c2386aa5cc2cb244d52de51494a1a94228caa56c2ed17712aee37786f1157552ae1ea9244a88b0edc1da89f8958f28841768ac694435114584465b85da2fec586865b17851b0651086c1148d529e3c28781149952961748bc0a9430bac509549fa8da51f65f382e918bd46764fa919d14992bde57b8a2a9b93088408d8dc8a88b2efc7248bfca8132fec1768cc08feb1d8c3ad87f48cb71e1c32d46c185d650244fa83b50d815026a1d82eb242e27d29c9c95509fe14145eb8aa1046a1da49c99409087a4c12a1dca2505d629d256dc67715b54a4684f82cb20c14676112947c9443285c4f38a13044a1a4ca3e4789942e28844f3878918e7046c27281f926212dae175878113da2dac3614c699dae50eca3f84ff13b12fbe5eb8a499492286a5eccbd923392f5e5eb82ed05d231a25f0c2ed11752f6663982f517b112d617a885917c220bc06c84b497af2f5c17a8beea33b51145364f5b9432291c532c2eb14b5292652482eb14c931ce63982e917f12ffe7ad919d18f20ba45ff519da33a4a427adcf5b14e5526e55a82ed1539521e5758aab05da2782550d4871542275417589cea91f29345d389f497b30bb45ec5487958a277c1748aa8a8ff2a9c57282ed13b951f61da8e1aa88b287c1758a4a9eb746745274f4d8a022fc25f6c5050a062fb276bc15528893b367a680ef1dae0b2c7664f4d9e9a0b2c7ad54759982331429f8b4ca8df071c4fc4c7794de29dc29f89f697e729a465c82ed17e531d6181885698d71de463b4c678c662bb261ac3a106292e561d68c3495b7046c3788b94958f2d1c6618e4918452b0e3c483fc958309c41348352860f2b041838c67158613fc56d4307958231d41838ac6958331ac6338ac309fe2b041758aa498cf14142818c6698d731d4563850118d551762e7843ea7d74fac61983ad165551666608aeb169a2db46624e1b8f0a386aa28c5a91c85513688a864b222539563c28e549aef16a46bb544b98f60f0c59554498c220a6aa1fc02306292b1e5638aeaa7df16249f75437803a005413091c500d550b618f90b4a847439c7ef8323215550469338276958f2b1c1758aaaa81f489456b4ac395ca2b0c1758aa6a81b053446c53af870e4eba591c3a7076a0edc59154038236215a82bc5c720ad4ffe09c84e498d72fc41758c6a98cf319c5f653fba4d2173c23453f7858e0e7c14d41d1844e07429f7c58b0c891b0643988590a6e20b42b988bf0d814fb62d49488a62308941da8ba726220722580c3b5074e2c029f5c3b5074e2c7a9f2d3e505d60ed41db8b0ea7cb0ed41db8b4e99630e8c1ef4c75998231d41758bfa98cf32c41758c66a7c31f4c25553dd8cca49329ecc09f013a08729e7c49908d14f261819384a73f13342984a91952215c29cdc0a904393996286939281d701bc07582f11cc903ae037875b01d64bac713875b01d64bac62f52d3844e4b4a9bdc50d23ad4d862e585d104ed4d661329355802a0922987c4ff027e421297bcaa305ce2b52979c4ff159d49c60858124a46f008c09351f59f963f3c35a8fc2a37b141462e5193826e302a360c6730d8144762d294889c93046c11087790cee2e3a075c06f01d60b947248a5a8fbf1bbc29e819d0fbd432e405832e90b719dc3c1885aa10b14ec0ce88d0a02f3f9c1018350959b2b3440a4f578a0a2db2075ce4901d62f9a74fc2a31eb93a768de93909c9303ac0378ded85e60b9c50c41cb90f607e490581ca9afb007407192f6995f0bcc4eb4acd901a0cb2075cacd01d6327a61fc11b16212dae1108b6a95ef2bdc4f74acd81d62b3257bc221026e046c0b68a3b0f960c0c9b04adf8cee297a566c06f05e6296247ec227033646c4472838890cb010436641bd837a0ab414f9078837b41bc15190e4834742147ab40f78ec61d6c39f84a90e8103ae037875b034630fc07b8e9d1fce101c3aa8237169a29cc05b8aeb184e04dc1d282311d3a155c0f0811b260e03ac66283cb189d03de61f81a311fa01bc3b1875b0c6e1e0c07b8af713be2ad456682ef0d262b147f38407040208dc1d28a83016e22ec5d19399037a21f42358adf10ca14d425b84c719022b6a57bc0f7187e068c03781e115ee306207bcc3f0eaa03da61fc06f05e6297403782f3187e275a645c36315ed30fe645806f03c2)))) (q (q (ReplayFast.packedGroup 6 0x2bda0aec0bf074a03ac5ff8aa110ee3d6c0b783cf02ba14145ec415d845204dc1b1815d2986046c0b687cb102647b4181847482df3d6c1c08aa117fe21dc1b1946d10a1057634983631c36176c09b836319aa1fcc036824b0d7902fe3ad80bf06ae101c55b40bf817e0ccc3ad815d17b251fc2058203058a03ac2e58b4717f2308c1f580d70d2604dc45d811b0eb6102c1008229158e12d40b687f50f9a1f3c339880d26520cd43a681bb0fa9057605f833302ba03ac0b7861b14f505be550823101d62a8c1768a83156a1a4c45d87830ae22a3443e816f15d9072e953859c82df22fc25987f482bb0ccc05f81cb0eb6102c10085050f0603ac3b1815d056e0e847158bdd05da395c60383ad0b0d0576118930310fa1f3c28280eb0ec638ac5ee82ed1cae046c546816f02da30a407794ab0a6e05720e5ca21017f0ccc07580bf0ec61d6c5ff94870b865024203840b06ae080c0e58a4901de0b1c30888fb2812196c5228c27295604dc29b8e5e866729643ad80eb146a2974597840b0406080410f87830ec60ccc4e889cb139e289c30382b70742274c46b819b075a2a42513c75b0816080c10f8407017e03ac163861111ae1e0c2b88a8d10fa278c45f87f50ce64c62199c3331c5627a43198b6686671d6c205821f260621ec905887d101e1f3c28282010ec638ac4f4811b16ce05b43fa94ab03f219cc29b84c106660eb4180928d144d2cbe5508a219c5621da162d47f01d60b141768a85165d0b163038a2109fa0b145f64a2181d618cc5104b2f8c662b1a53dca7b15064adc6334a7b8c360bb453d92b70c662ab2524c0eb0c0e521c52e94090396292447dc4fd0a020b1447d4a4981de18cc522d4090cb62d3496a8cc491af13f41628c6890ef2daca5b48559f7a0b2c7e447ff875a0ebc5974771876a0e9c4f546bd870209da2b5c78518d50b3e1e18c4c81ef1bc451f40cf8cee1de41178367282e35049e840bf817e1d6c975856a817f03ac06880f7016203ac3ad82cf017e15ac1ea840708160d5c1b6947f043e080452c80cf0969172e1768be4896b172c5a38c23023604dc25a816d0e9a1f2c57c8813189648648f645cb8f020bb45848bbf096b04dc08d87630eb62e3c0b686730f961d04409853723da0c8446b42c5a54e191205fc0f728fe15ac25a80f7059e02fc067cbe117c902fe07b80eb019e03241678369017e0b145a38cc31c92308c1b68850858b1d6c3b482ed1442256c584836d238a046c203940d06a20b141e382e110a915ae07b8bd889cb2f7c1748c00896b03dc52c4433823631d2167d40914dd05c6119857081ef03ac06887710b9608c425a875b01ee4bac2b5878301d618dc3b48571086621e43ff86bd06ce0d745958bdb16d6035c5d4824b059e139413c82bf17be05c4a258d490a7e4e3c37794b318dd1af62e5875b01ee4bac07584b50ee215ac35e8a4516d613963b492e901d6091427247718b9612d43ad80f725d615ac05f80eb0ee21d8c3b484fd09fe022c5eb936104ee493c732814724b60afc15a83a1087a238c93344338eb603dc97585cb0ad610cc43b44e5a762139243bc0eb096a03dc12285cb0eb64bac2b587690d7a29145b584e527624ba225ac75b01ee4bac2b580eb0ed20d5c1b985cb16d61af427e84ff01162f5c95a8e6524b610c4322879b0c220afc8f584b5018a4e4a25ad46d0c6e4fac62f82e909691af6068875b25d621dc62f82e90d7a2c2a522c231148a292243bc75b25d651b23c4c1a9079a0e7a2e5c75b01ee4bac7ad44e58ec61d6c16182bf0e7d03de075875b09ca172c07584e50f120d5c1b68bf10ad603dc63988ba81ef1d6c11889190f0615c443e88bf18e62a0c55a88770d262bb435f83d50ce603da639c2ed15452fc65f8856a8d830f543604bf19c562f741768c1897bb38ac5dd478981d613942b5878913ad2d9e11685050f0621dc7158a368f1308b4282836d06ae1d6c48c878301621d8c981887d10f61f3c9058e2b13d221dc4638dc9146e14dc1d286c089cb15ac0758aa109ca03443c44a29875e30ca3c4c369045a14143c180b117ba530c5b38a4889cb03ac0688aa1045a15ac2828783016203aca56878909ca27b443b8a2914a12d9e11685050f061d8c3ad858716ce231a5eec2f505d231cc5854b6ba7660bd4a5244e585d6523c4fa882f023613941da87dd1ac528a611685050f061d8c3ad930310fa21ec44287cf241620c4a478a2913da231c6e48b678a6e0e94526c6330e8529263c194c310ee2f7a522d3e519bd15ae3ad856b25d62ffa2b5d48701d603445ff8a5d016203ac3ad81cb06ae172a0e5c0eb0ec61d6c2b583d5080e0db4522865b03962d32522c75b01d60f54205820309fa140447d92a70c8a2e449f786070d0a1fd247dca8505da2fc20e5c11b07aa072c29b86c18c6649122b5c22d0d8233145a683c3150a51620e5c22d0ad6072c96748f985da29ec54f87d91559214609488ab023a1a0c7f746c185da2c349838c028cf30bb45e140bf84e602fc3ad80eb0b970afc203449589fa47f4634443385da0d9c5ea41738f061a4427f8494817f527c5ff89550be209cc2e580b101d61da4a5381731f2252b41b3814d028a4ba40458a4d142e2f645b589ed08662924286925b0326493c05f88e3022a184493f8b668867172c2ed84ff0d220d9c47d88f90ed2) (q (ReplayFast.packedGroup 6 0x1ab472d85df0cf610dc3bd84e2a39b35b407382cd107e1ed43478e45006e046c03c519fa9d212242438dc51a7e0aa474a4e099d320ca47044d6d8d1e391413a8d0b0062473474a8425107e1ed48cf829d1ad9467e58c8d3f04ea342c3e080ef233d35b613a8d0b0b624c846b651cd8d1e391413a8d0b0b52220c41f87b5239935b66b682cd04e601e40b08e08a39b09d46858031059a1dbc10d82170eba08243b5826b04e601e416f83531c123f9c8dec35b10ed1a3e347845700091a3e8de868e902b08f440a51bda37a110472d51bd893634fc2ed80e70066126474a8a4581de29128cfc0bd28aa02446e294e91cd946769b18882859b15840278051059944a607d80f9225144de32a8653225337a45a08e7a90571dfc1b388af105a4a1441550cb8efa4b1a840c1af022523ae475827e896b0d7418186f10cee432c409881d096915f62be8820a0e714fc113938ea0b3080c7f34fbd8d3a13ca7adc3f30c861dd2738c03b025906ce0d98e709eaf1cbc3414e7d8cc2198c43141b5836a1c241cf437d86fa08e42044e71835e00a2641c55d0aae320a732c1b525d9397e2a5852c8e0b1c04382859c9caf005c91b4e55853a337a713c04101a5386e00780b890d7217443541cb883210b40e54e078d72179a548c551152138163c784069b930adc9dc4d6385560e14165827a9a9317ec23c4d41805a01da68fc5c7009e20d4a4291cf2755337e02385bd0491335613a85b1264209cc0c94c798a1e2daa3fec23f0ff931de11991cc98df0fc434f877498d7467c132439987324e9a634d3270621319e4d686771351199e33586670ee9313636c93489807198432f8774980316ec3434bf38dfe0e8a5f8ce071c0a08725f0c69b0d3216725efc2b726d12f761bb92dc97b71e1c5d14bd78f1a1cf25e8c625265a000a5c7c73b03d92e1633e855496d71a7427c407d899a14d203dc07d000201ea305c60b09012d9e2e9877496bf495c0f64b47824604841f992bb043a069c982471d80fe1c725a1c41d083212aa597c37323652c3e1d783b718592c3631a84aa961305140c64af78b66519431a4aef95ee2bbc583c2f505de2e6a57bcaf7148d2bee53982ef17612bde52d82f114092bbe5c18e2718bd2b6e5c58d4d18f12b1e2c485910c692a461ec86330e8929ee1db877f25f64f1a535c6090c6912ce4168829102e2074259833e94a303440f94a49812a0012522c0510c9616848944a298f0e1df463d4a27850a0b62039c02f00e50d26086834890af184442b456b8f0615aa510c36323d9280e2db9338928f1aa484048fb82962e1247cc70515dd23961e893b489c7157427148d78ea249a245dc75127f5226e5018afb16bd22363c1856c9113488490047538ea6328221cca8f08722e6242dc85b193d217e62e8b250a76316a310c6211069216e89b8ad48ffb180c3fe819690af174468f48518bf617f4839481f8b9e191240ac05723f520361658cd08fe7217c6e747dfa38606523ecc883006239f23eac051009e4162337c66f29891f3663091bd157d13060ce853b09811e760b18fde8ea7324c2808ad680a7014c9798ad28ea3106c20c84688e9b0a0c0d483cd07411af608586708cf32c5c472930a8afb203c2be465b9df603bc7bd46378f061e722e1c677091b1e0c27f8d530919161e045827689cb082c10980af2385125624a93e50786530a05fc0bf0eb64bac0dd44b5913612ce0fc838c892b139417a8bde82bb05744fa44758786294212cc8e327a907ee02b8256817f1d6c07580bf123207ec12c947c858b0edc51442598eb62464a3641fd87b21d8c3ad8551149907ee05f80eb0eb624647ad40bf81d61d8c3ad8769017e06ec1b684071fce0e941e383d5043e080410183510602238c0fd81fd290e51fc3c188f915062af43ec8aec83fb07f412c82c505da2d3c58f8b470cee1bc4282938f0a6e14e42988b42858b2c2458783690a0a216c29b85390a622c1a12cd3a3169907f60fe825902360b146258cc310ae1f7c29b853117e50b161b48783058909661768369023611d45fe8bcd0cee09645a4447586d21e04162c5050b0d07f6a04811b03fa313c1628cc483fb0bb43c38bd10fb2300a0fdc49503f6521c4e589d313c651fc33b86f10a7e4e3a0fdc47503f607f453a833314d911d64fb89f913e60da442d85370a7214c44f841fd83f61e041b4811b03fa14dc298847514e21f7c534447596da14ec53541fd928e29c442b8a3e83f7290c53b8c77280506eea4f8f5a82df140c9ff415d8f8a27b205fc0eb0c6e02fc1d2815d078e0f540b781fd03f6526c1f4869306ba11d45418abd15da0c0c3788779037511d63c088f928fd07ee0fd8c1905da2eea199c3691ead07ee31b83e906c61a4c23a8333169e2c7c3bc83030de247b440a8817103e22240fd838c866730f408d813706c60cca23ac2ed160a0bb41b184751c56046c33b8363179a4c4c2be8e7123d911d609b836317a6046c199c30303362be48f68751294620520fed48703fa19e461341fd845207f41768b4d189e331408d8303058b51d442b41fd826e0d6c5e88b0d18060c0c08d8b4915f220843a9933a82df18dc51a8a5d02de277c4e889cb13a6278c3c083e90d260c0c37881bb9692208440f8817111a07f444d416f9456297451a816f0a0a29c451f89f315b6287a0b7ca5d146a) (ReplayFast.packedGroup 6 0xf7c3858d51133222725dbc2a900ba36443db8999a3be1fce165870e849f093c71085a9042a0864103820f1a2234ec3f9831917e11fce02e82711a0e0946027899c849f0fcc1f7944f08563a3c30d84211c52093c4cc87390955093e2158e8f07e60fbca278e6900ba08f471487f31ad217ec2d4824f1bd239dc3318207041e07b439c8c00849f0fcc1f7944f0fe635a407c8e291a760e942158e8f0c36108402e84ab0e722ee4128824f176d2ee61f983ef289e39a404880350b52104402e823d26bd2ede29b83ef07e20fcc1f68bb7178a2ee43788bbf04664e3a4ccc3ef07da0f7a3f9ce6908563a3c3b3820f1c2614cc741929d1cee145c3f9442b8b5210441f783f107e610ac6e0944f1cd217ec6888d3b084e20d44cc8d6906460cac6f18e2106220acc2cb931c9333017411e8d311bc619543f485c71d0e085410c8207041e0c74379c27317e110ae379842b1c2e39da379cd69064638d46f1442b9afe378c1f783ed085634ec1908e21057e365a215c10b1afe378c379842b1d060e144cc8e209c2f38d46f186550b52017425b81031c2e391491584271a760b2c8ee91df113a38f2722c5fd0b52104402e823d106a20e48ef87e9243e38f469d808f0e1e093c01a87949c7b17f415188611c7349447104e358bfa16a4210841100ba08f46988d7f19b635a473b8035011e109c07d8653106a1e548ef87e9049e1c3a70bce770ca6385c2d88e869c2f16a4208805d0b8e067ca854e0987aa102a6fcc30321550e2e2b0932a83f30c0c43e8879102e20741c6838b03f209e419d824b05b50e260cd838889e313c421f4de988224b2c32e921a9bb723941cf87030d0d36de2d994f29ac70fa409b87e099af081c10a818e96ef2b545bb8ad2995f1d3c1c64b77995e2a3c4eb82ed15464d9c55c8cd714fa052456c83ad195e2a3c6b18b7715ae1e442038db706e20c0c5584d6399ae29f41ea83c715b2052455c4b7793ae2b545bb82f3151d357e3c1930e96ef2ddc1b68ab11ac60e941ea83c71abe2b626b1cd6315724d9c6cecaa31b3a275a6e2c6ff2489358e5bb836d1562335c53e83ad1ac60c0c56c8ad51b6f335c53e8ad313ae18cc6db85370a76491437e8ad09b6f066c96892d710f202c440e82c704f20e225bbcd6d15b2275c6b18ab926ce2dda6cec2ed15a935b61ea8e049ac7335c53e814915a5357e25a8ab89a7f013c88e4cd7846e335c9f98ad69a5b16242c9868699af335c685ca8f195e2b5267cc2a920f5335e4eb924315b22ddc9b38ab90eaa2ac4639c3af09692dde6398ad496af0a4c052939a96ab0dc434f86e8908719bc9ea47998bd217bc2ce468f8b5216942d591968bbf16942d5918e86630d9c1db86770661148e34f83508a434cdc0f544e38116064a22dc79904a9114e02e83ef07e20fcc29085231b6e138c2298d2d19b6376c22d82bf1c2e0e145db833904e637e222dc45319b6376c29184e308b6392c1f783f107e6391c3258bcf06062f02229c5231b6e116c72584e30e1e1fdc3f6805d208e38d42918db708b6392c271870f23be227429085fd053a510c72384530a4636dc22d8e4b09c61c3c3fd87bf291a02c4290829d19f250f4a1c45238a4634b4290868f01de33e41598e170bbe210c6ed48a980660704060468f87e60fbca278e3908b6392c2918d2d0bf6148414e82b31c2e177c6ed88a9287a1a3ca4c8e4f0f82229c43048a98a420acc70b884384e20c646fc468f87e60fbca278e3908b6392c2918d2d291a1054290829d00ba08f467c943d009e52643db91e50f2a352408180f90a2a38f494e8d5e8a470ad4290c3ef08b6392c2908d1d1a5a1a3c29182e907e60a542cb83f10526008c18b8ddb055e27fc18189fc8a470fb422d8e4b0a42347469682af07e22d941f78b7707e60a542cb829300460c5c291468f87e6116c72585211a3a34b415783f116a60fbc14a85970526008c18b8ddb06062d52290c45b1c9636dc27182a30a41148e1818dda8a430fcc5ac445b87de0fcc1f685210a46116c6db84e3053e2d5a291c521056e0b0c6db84e30a46376c2efcd831a62393c1958d5e8a4734b402e83ef07e20fcc1c28d63176e1fdc19c87ed1bf20174138827319f2522c72345219c2e0b0470b83ef040e083c1f694bf07ba0f6c58c8b8e89c701741658db6859b479c01d894d0256075c0ba422b845608bc4ee415f8d1e39146b680050b4a039c01b922b1072487c41f87c1106a057c68582cd1cda148469f85231b8a026c271452381ce0ad455982711c1114863478e451ada00142d280e7006e48ac41a883f0f8220e490f82cd1cda024429082691b3914863478e451ada039c01b9129082208f43ca884300ae396a271c68f1c8a35b407380372252001402585a5082208fc30187950fd2210c89b8e5b1d32015c52442cda3be1a3c7228d6d01ce00dc00285a529d21224243919f1b8a34fc74a870f28aa0bb4a0c415f8d1e39146b680050b4a039c01b922b106a44a420882cd02be39b4a7484891b8a34fc11f808f0f29057e166868f1c8a35b400285a501ce00dc915883723b620d48e7804b02be292412a8cc92911057e166883723b620ec454883f0f9220d442e88410d1e39146b680e7006e44a4002804b0b4a335c2b08e99226e4734191811f1bd205540b1815f16823a1473d84c50986148429185130892))) (q (ReplayFast.packedGroup 6 0x38e46b6896b123e0d5c1bd8e2b13750e163aa822326ce02c44be896d0bba270c97683850fae2074498c30316911776013841d083e2be471c83d50bba26dc490811b075a3fda495c025003605a40699367004e166c3aa8317125224ac4988e9d126a0dec2928d6d121e24dc1ad830325da42ba74ecc7d121e38e4639893698fb0d8c7154b43883a107c9c4852d04021d5c2054af9883a107ca4e42bb92f606649c441698e4205a49b382bb126724cc4bf89c7029226fa15dc633168505a63aa8419083a0aec390936709561c843198991126e260c4b9855d01b2088c0cd83e7058205a2579c937124e04dc08d835b15f105a639189271386358c3c38169110a26d45ed8cd909fa4b144e4492f8f1e0f2c579928c8e43163c00d82488577163c2cc8419083a1c2c5868419083a107c255861b25da1c849c4852d040208343ab876308160aec16e4721a6ce1dec3aa892f044631f44db897d12da0ec474e872098fb15bc43d88b50e4225ec1e18c7c925f24c4495892f04624472976d3670eaa4bb4498892b125214e4639892f126a4e2410093f2a5db14f429f89b712fa25b49c48c7304024fcc4e052d3925a14fc4cf52cf9f5e03bc79452c7828e13d2962c69d070d49fe20d841f028e143427a472187621c8272fc41d083e1bf472f524583564e2291bc92d133e491491b81ab133606a44bb890104624b144c29243135a0ebc93f52c5a46e49145a181f30356266c0d48977258a4b1c31989aca58f163c99052c584660ea493f52c184660ea463e52bf81b2262a94ec5050a024a744d4869d132d4ace20d841f026e04e4934529d89fa14041c38996a50b46a4960527f88321074255861b18f949a64b393d5132d48de013801b248a07cc91b81f0a48b163ca645237846a04aa7fbcff51ff6145c7fb5231a9c6238c087812e881b0dc434f835104061032324c19b044e1e0c27f864910fa21e443d88bf103a482c3cf81cd06360c8c9e8466b8cd6133a90cc235278947ee1b78fe6a3db08d49ca51eb8dfa13528eec5b31d1d474e33384d4a39b0f349624b7b96f631cc5b751bd844e14ec959519f8a7e089c91851378c0e18243ba5129a7b24de2199c3c30665378e6f1840aa23b0ebc63e502b8b66093a74cc6310c5a167274ac7591fcd3a3e937859d0c1a0b72745c7570ce13a1e34f8b0b8f1a1ba24fac9f505d22c2a742c2050eb60b72741d41923a6065a73dc023025539de0a58e169cdb1ba43c686869b431da43ad86e89a9b19f433f859c9a670f4c93b4cc3840a0b72625cda123192d563c88b54981f303c1ad835915892f0e6608c23198631cc6254afb86b62f0a56dcadb15f635346994e698f1e516a607cab506ca303a725c2b324e9232e19c82568bcf00d4915883723b6178c2f385c71c960abc4654e4b9c96417a72dc64b106e232c8ed82a30bc6171c8154e4f8ba61a7421f4e478546391a725c6b904e240fa723c2cb0bfa1abc005827e9c8b01c41244e3da6461b9a71cc3d5257d38d6213803526c538a68de8aa09c430d941b38ad69c2f1a7427b4e1385be37a60388a789ad318346b44bdd8b2e2f726f1c20505bd370681d82cb20e9367e20d843b029613dc265859c9b2f16942e38cac9b070ad41fc48cb906e20e48ed921f1196178a6bfc2ab11512afe5bb8abe9ad303fc14a80a505bd15d601a808f017a1edc3e091df107e09fc2ba922a9a77238c90a4d11828e1a7428784f6857b183415e85788d5308c498041518d52054228fc51f14fd341e11c8b0899f3448c67c8f7a9a030a2c38383a297bb0a1c4644bd3875e0c0c9c893e927090a062e382809773059ca3547f7809e367a17dc7f710060bea3f6d2810bc9178632582af0b8e16843f982cb0fee1fb48ed880304a617841b08d00948b00b45224bb78596116a5c7c5b90d0d2c0612d82de949b144427149998d3e2f72391c379280d10ae1e186770e450e160cd83b1039d0df63c8837c84b3096490a427d8b16165c34342198432114c1c28e2114ce34ec4cc8e8b19be0acc6e0805d05961c3c8ef889d0ff61efc14e842b04fa3644a21802d1d0e09d46834999870a388410c84530582337a13ec3851c420fbc1f681b907be0f6c13e86331d1509f613e83ed07de0e1471081b91d060f6c10c8453042a081c53382b31a7637040e189991ad21684743812908be09cc0ca442b87de0fcc2fe85fb1b82513c734438588560e146b4831f1b06378a215c385160235a21c2c3ef07e24e1c6f1838506423a3a1c2c21908a6337c1d282150ece1d7c103827d070a04a4045819506fe29343414385840e083c06881f084fb086424b845284330e146b4827d0162086474587351c4210ac6f18d8316030cac747442b84323a2c13e80b1070a10ac39ac3ef040e083c1f682c107b62e3c1ee442b870a35a418f8e20870b09f405882191d1651dc6e0805d07de081c10783f307da52fc6988e211bc60e141658bc706422c041db8e8f03e21cd45e9427d84323a2c58c8d3a849f198c343421987de0fc42158e8f0432366c6f1421988563a3c02e82150432081c107824f1b822edc13e87f70fda5444710831917e209cc1388e8729aa341a13ecbb7049e37042158e8f0b7638e42fe805d054e0e14165827c976f34ec01a824f1b8210ac74785a90c362edc0dc89991c420704a758d6893330aa402e83ef07da) (q (ReplayFast.packedGroup 6 0x22a495883fb1f91239e0488035081e106c20f913d22623fe482492cb01f608f495045df833223442cd801b0b4a09d413885df222636dc8a286c307ee261470293ac91a3066446885a90b4a09d48c648d191a200940488035245620d441f8839239e1f0490f80bd1122066420d827504d2192c1769175208e4172468c025012200d40cc841b22ee48ac41a883f239e1f0405e827504d2463482f85e705da411a456c1a9073521fe20c887e8fb716943258e82804b06640128419083a107c13a827104d222b48ab915b1f1a4584877905311a21f6c24f924522be145c4a248d188320afc16182b5224e458c84683f70c960b2c0b4895c915b066404588ad0b1e006c12488d111ce03447c148e78b1e006c124819904d209d492882c105663e947d385a51cb64802468c58f003609240cc826904ea009c93088d124a20b041598fa51e7a3e9c2d28e5b18ad23460cc826904ea45147c18ff90b4a0b0c15a8c571cb6451a456c8ad0332022c13886c312360da44d448ad833209c47b9819904ea09c488985a5083643dc2c7801b04922c6415a9115289a41d4a3d92f928311c361d2870c90ff1b0c89347518f6e4794671470d87ee501c4c246c3874a0fdc4c2864f8f22101a1c3c5c50a3d07e62d48882839f44041fb91388333106c20c84690be6176c20f891f033226fc48489c5174608c443e88bf039e4f5c4b793d513660d9c0b941cf8836106423489090be6247c4df8ba310fa22fc11889c50bb6107c0b4898512ba0b944a787510e46248c892896f27aa26cc1b481728333106c20c84690be6247c2ed81cf12aa066448382ed12b506660cc82ed17b60bcc4af887d127222fc0fc868b0d220e1c4ac41f98d861aec1ab8d6d0cee25820ccc55711fe242c479863907d60b9c47781f90c9e466466c819911ce38e4486464f90fa21e443f88bf115a193c361870d06ae35b448641f98d161a441c38902839f106c20f816905ea0bc4485890711de08cc8d8887d117e4f5c47a93d5039e240c0fc88e690331d843ab86e48ea30f4c1ea83c7126518f628b8d8a83f717240fd43858dc60aee3b0873e83f30dac0b941cf8b36009c1b9825b26d24abc1418314833314dc29f8539057505a64c281690332073c4968337120214dc20e841f0e424d9c1e98d33248624641ab87570eb61e44a4b81f90e460e120fcc1f90e4618f20fcc9c51382260462392d1075e07e231ecc73122a38ac4be45c387924a120e7c199130a05a448085370b1e006c0e78751103223442e183d30491170e2c7801b049208dc9b3840b0f222414118863d0b8625ba482c96d06de248231ec23125a221ec45a85c312e6258c4b886f1075e49e22e1c3570b36163c2cc85950836107c9ea836f0c7a249c2e1892491a334cc39048198eaa24a23f0c31509591d460e7878f2486243c494823923f5073e0e792431259073e2c7801b039e0922219c23727e5073e9b385370eaa24a44b98963046e24641e983af080a25b43c8835712e214149ae4199930a05a448085370836107c11188d1039e4d9c0cc84330ea21d544b289630aba03641d7811b07ce066c37881cd0fae1f743d388d5026204e493c896912e21a7427d47518eaa25ca219c199039e4d9c4808155037210cc4c889830aba2bca219c43312ed19e62f987508867088c29b84328333073c9b38901033203644c88975122e149433c8c73131d06660e793671202066433c8755122519e62cd8027062a259c256c23906de051474a8350833319e49b3841d083e12b40cc819d033625ec48a85350eae4baa33cc5570aba2632256d367044612b444288c50fc2149440c8131027e241433c8525076212d458b89c0920b106c20f8983130225e41ae86931ae213f427a481987d207fc40c882312ee24c44e4835d1b251f861f48223124e24541d887e103fe208c49847e18b36163c2cc85950836107c098813f0c7a13ec34e84b5124912b61f4936704461f84098813f095920963b482da8cf3249c93f89b4895b209448284ad0cf224c448a46798836107c97586791361241620d841f124e26d433c92ea895b12b40a48914895b106c20f92eb0eb213ec0a48978839f2404111859b0b1e16642ca841b083e073c49f89530aba03643aa893b07d2252c58b8879110a12b46b187a7122204c409f92eb128619e63ac84fa895b107420f819d03362514732893c839f240429b82f3016e107420f89c7078a073c4dc8e6512fe26fc378919f054619e20e7c223033a073c905887b095a26fa468c721130a38e49b38169120214dc4c5899f12ee03641f3819b134a2afc9598787253a23420b4c16912010aee4749245120905a64c282bb02d1247e48f89c10f0e271248fc7810f0626fa463d1af05bd177611b93e2894f08dc1eb9288870b271c4c18991137a272449389730c721e041f381a10aba036437a822919f90aee15d83850b1e492a1c2d2430b1e166420c841d16190aee013801b07a61c8c0958a5082d32614012801b02d2034c495875504464d9c05883850bba25d44b180d90576260c57c88c70a7625ea15dc557162e21ec442920b05760e943918b43122a25ec0ce8d628577319425382ba918f38e46b6891506f6231c4c045dd8eaa066c0a483ad0bba14ec25392d70fae20749c8896e8bbb155c20e841f0bba25cc57989bd25d61d5c29645dd95f2) (ReplayFast.packedGroup 6 0x24f6022941a908f211c0fd493b8566337a49cc02f1ab524de2e78b66926b473c3578795059235ba00dc01b1d1d24ce00d91dc9263006c6a6492d80363a62495c01b271524a600d8bdc8f33006c3cc470580361c120d9c01b0365148600d8520924f006c99b492580362f82491c01b168d248600d92f08fbf006c3ef44e58036139248fc01b286d246e00d936c922f006c644491580364c123f5c01b0fd5244e00d926e9223006c9a648c980362322487c01b247107d600d81f48df7006c37d490d803647a2485c01b2389242600d91c2920f006c8e34029803600a22cec01b0b390cfe4168829102e207419f490594464042451c7150c490bf667388a305f91cd609783de8e3b2c6439a45d381c61c720b7c78502dd05c63c5817089e3174c27849038dfa4d921b7c36f1a0d08ae119822a80fb06bc03e49018d322e1247fc78b145123de00d92ba91eb0da494548f386ba261a45ec22725a90dae1ae88bc82df0dac0b748e98d46503246cc35d1c91222e1e18b6c90ff088498348158efa2d8a30fc3c50c3d1ffe15c8ea08e430a7c686470d87d2321a364c6a311b118e61d387fe86830d04416459b874e166a2f3d0bb06363fea2cdc3591bf1165601a8d908b1f0dec32745698eb64cfa2aec14718f1156e16c875b040a3f9a2abcbf307b5106629e84188a930d3c1a6875920b10cfe657833e8a4706a443f83a10cda1d5c189836d09d112e636486d30ee9107e151854881bf00dc06f43fb8ed21d6c37041a18d3617620b4c03701f6037e531922a804f172440a4025844e08941118a4a80430edc1da8b3e8037163c00d84b9133e00940368941083e05a44c280df004216541bd802704ca0e3a012c3fb004a037c288891b134a1e1c0d083fb25664bf225ac463071d107e4d281a107f620148d182f5076e0ed41d3890d11d22ccc47b441d86f635b2013c0df0f22101c1e380268343037c0d085110bcd06860d0891a871f17cc13b402781be166c01383150819068606f81a106ae166c0138365130a1e447f38203062a148c1c7441b8ec61d020d0c3650341102634f835287531df42b6438f86b6259a0d0c3570e42037c4c281998f220f1c20340df81be24b420d80df071e0f442a8923681bf06844bb841f083a399406f89a907520f944cf878307f6266c9599085257e240206fc41f083a39944d4899f0f060ea41fd81690332266c9598957210a037c4c543a9871e0ea42a881b9071e06844bb83d1246d0ea61c78e5f0752266c496853b133d0ea61c78e5f13520fec20d83a90332266c480892d1236267c95f8d5f12ce10245d08984881308e41b7878f079610221d4c3a91235106e0d08976875349fc4cb40db8062036a1c7c98b033226b420f841d034225dc732899b0dde15644d4877911e60fec4cf8539071e21e44428831110e18fc4ab886b02d106661f283eb03310e3e3c1856886c31a4c1b086be834312d4496899f071e491431c89a9133614e40d08c7312cd0e3e29b89a90c721de437883e707f615340d088f3133e259c2ab898b0e1a20bc445863f12ae05a41d4855c834326a431c87790de20f9c1fd841b083e4f542ad88f3133e266c0d0898b0e1a208c417888b0c7e255c0b483a910b20e3c1ab827926d11c3643885688c7318e44d6455d86c2216225ac639135a06e496983b113521de4378863907060fec2cd802711e6157448d8c67062a1c7c25a88d312ce22fc35f8367095a26122aec8f3076226a43bc86f103360f9c11092b311ea255c4c5855d0e1923d64d483fb02d20dac439899e8c73397c31c48f39352106c20f88f28c7326944cd899f123e18e448048f38d221a4c93446398dea15641f389a907f62f6c43c88f30d2218e2479c3fb17b621e42ac89a90836107c4cb93d512ce1a4c31cc8870c72262a477c78f25d5239e2d28c570b8a486a324c3ad0a761922468d2cd111921fe1e488ac90d70edc1b388588ab7156c2ac89ae8e1b18fc6d946c3a676208233cc78f1c11166611a81eb04160642261d26d09b6040c32e886b09850fee4cf84fd0b3219e44cb83fb253a246a33cc4ff1351166627e92c50cf216644cb467989fa179e04586788bbf0dfc5264599933e140448d4419844a06740e6440f8dde1dfc38f43fb8836107c96341cf8d3e0d3a0ccc16912ad00960cc8419004a073c13a827104d24584877905307f6459437386b512a20c9c89382c1081d0fee0e78419033209a4829827121de09d48b080250b1e006c1fd8db70492103e8b182b30bc242321fdc419039e066413890ef0b36449c43f83f70bbd073e1fd841d039e44e40cc859b0b1e16642ca801b04ea09c48be9101081e0b046db91810dce1ad49ef440f883a0fec0cc827522fa1694134802522fe192c2f341cf87f606642cd841d074a103c8c082712202073c36185df930a3814926440f87f610740cc8271064e44021fdc8e70bbe06644688025012200d4013858f0036106c124827504e209a416082b7081e307c41a883f106e0fec8ef87c123b603040dc88ef032e49843868dc091df425484d90752902427a207c40f0836107c8a4913d22624514824907f0ca617143fec2cb0ff9239e47381990bbe00940488035004e307c41f87c1018206e473848e791a2163c00d8249056e06641348db70bbe009401a88e724560fee04880b1106a20fc8ef87c10182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92466f803d1bba147c67641a1800e057c2dd876b042e0d4c3b7876504221994600831306221ce400c83a104920a2c498827708a20682462c00702be492434286651bb1002601d808b0011230e35c8c9a90cf3764a888d2481ab00bc03c80d512dd211670a88451af112be8f2885d095d21160b08d169043208401b803119c120866b0802f19f51dce26d84b3108a507237ac0d1141916d603c88cf023d16063258e4c8967136c3754467890236f21b0c9f913e214e44f940fd99ee058c71140078966119c524824b0ed6085c2da85810db616ec9d883550dea4a6c07e835709fa19cc003876f043615842af837910be0b7c3c28361118623144338831174e2ce459a8b31166e2c14119813f12ca146c5fa45b588ce04042da808b253d1bd6003855f1622305429d8c168b6b16d425984671492092c3b5821706a6001c37a835b187e039a2dac4670b02001402585b50ac237ec2d287730a261ab469a477382aa119c00285b51bf6169425994cf1c06039c0b481c5038637dca888d288b0312cc23385b50ee625d42c08821096616d4233877312ea160410b821b041208445f8897701161bd24bbc77306d203f22c0c21b042e15841048211032a1c4c7208bf10b0234224bac4b308ce2924002804b0b6a09c44ba8e411a1229fc2d2804f106a20dca4491cf23b63324a45497584e21dcc23382170ac20824080818f0e2520862b0808b0e251dce233875d0ed61ba413884670eba1dac37486ad000a012c2da80070ac20dfc37a80e702362ce459a85011c82147c684446788c2157c003875d041209cc7f3885f0be6119a379c5eb0b39119e23393490965119e13984b308ce086c10b85610412084433e80fd06ce2fc4a0f871281fb001c07e45b58b6a1dcc00245b5842e115410485b508b2063c37a84b3043608444108d091ad6058437948218ac21c4c36c879f1ab2059c670479f82c605946784773842e115410485b508b2063c37a84b3299e176c073848309361dcc0b18d051a0631fc66e47738966533c73c8e6b18fe34f237ac00718851b5e08d8b388c8f2ce459a84ff167916d622b81008b0300145248d1f14fd12ce3ae87650a6e119c259873c88cf001c23394f08967001c3ae82090abe119ca78863309662cec57a82f110be3f9c97593f306da2afc25fc8f5167912ce003846729e218cc2af84b30a762e5c64c855f189112ce52c800708ce53c43198b9905e6327a233c0070abe119ca5a8b3888cf157c2c04007800e191c2598e7508ce14dc2da87650eba0ca47008ae304e61cf473980050e2a192c65343318b160922003c5370422082419881ed0b6a544429b821104120cc40f685b50dae001c2af84bf0a2e480a25fc5370422082419881ed0b6a49442d880050096167c3ae876515c61cf4533841508ce001c7408e7f1c7e1c542fd91ff1356297c41b883d0fca476c33a84be8daf15842af93a9099d191e29b821104120cc40f695110b69119e29b821104120cc40f685b52a220cc42338d670a6e084410481ed0eca1d742af8d790966359428b84a11aea1cf45a244b3866214dc1088209091207b2233c5370422082419881ed019a001c14e85610abe133c2c6824887af085c10486d72536119c0c64331800e0a744b840078b6a0e9429b8561041208442af8007192e2e5c64680d1272e0f4c1ec81ed1872316c64e81150466504c60a855f192e1e2c1198561191a085c3b5833106a62ea41ba8ad10e26191a198c25b17c60ba453240078b6a0e9429b8561041208443b5800706620f5c5cf8c9501a24e5c1e981ed1882318c37a82330f1612cc60e877306ca2b6469c81ba8ee7318c2b08c950f161bd411984b3183a085c3b58859105220743cf830112e60d4230ec4ff19510f5e2da83d907ae2e0c50282f517350cc65cc83d91945001e2da83a50a6e158410482110a722e6464780d1272e0f4c0f68c3b18ba045430e8bd3182e0cc412594d3022a158464789731c06001c26d87728663085c3b5835506021e7c410881d101e20a419893c719422664569497384e60402003c21b042e08241088d2917e21184003461d8ed60d941ac8ad3182e34e45f282e914b116d629b82090422157c0f880d112ea16d430e8b9f0a722e5a30ec2110a6e08240f881ef01a225d42da861d0eba25cc29c83b30816318a4b9c55f0782327230ed4d30abe387c24484a11c3a38bc28b8c9d172e187464c45b5842214dc10481f101a2157c2da8b9912ee12244b98e1c92ef25d41e08ca28b6b25d429b8209042207bca6981f101a2387c4bb8489094216d438d8ca292ef157c5d283c1197925d629b8209042207bc0f880d10eca1d74991874092e7145c64b44b38d2e0d6418184b307f925c699085b1020125be027804c92db04e4a00496b9be20c8c7534969809e014402649679c7e2d046ee49658d2e32024b1caa30a0a2fa24b0d3b1021246dc4cc812a9287250c0a584f492bf16bc36c81be92bb1bf474946478272191a4adc151070125662f2942900f1255e10b821b00d52556484818e92a71c04266886292a316bc34347538b5a18d2389c0530ea5019e0338712929f02b430b8296929708d495181ea8afb15f49c849458b5e198c36c8684928713cc48e86a106250bee15082fb0e1d131607d84c487531bbc29c888710f20ea24a0c7690eb61b8a49fc3d903e5) (q (ReplayFast.packedGroup 6 0x3e61398097812a03543b787650436085c3ae856104221dac2af8dd52996380c20b80971c2a194c07c8df70656356407382750b624c841358cf1053a0d4c6c282df270e08f41d094e909c20ad47008e110e7e34a42d385fb0e2e03bc3cb8a37049a289207cc0f901aa02546ea876f043616c407e82b307220924135801705be0a4a07ec0d501f209d467880951baa25bc6ac802f0abe1584a658e0301f616c49288d29082e36c407e82c11c221174047823f009e231207ec0d51a5209d4678876f043609ac6c282df05960a8407789fa81f303542af8561012a3754a658e03012e38543298417000e057c002804b0b4603e407e92511a5204046d8823f0342384424882c11c02337c3018dfb0fd220d460f41a181aa025c70a804b0abe158404a8dd52996380c3298417000e057c0cf8835084e125c6fd41018eba082415983911fce0f7207ec0d50abe158404a8dd52996380c04b8e1501fa37ec003815f0e76384407c80050096194c20b92511a52109c41a819f1b620acc1c88249002e006414c8597062903f606a800702be1cec708870b012e385400285a30096157c2b080951baa532c7018653082e337c14e82b31b62192c0cf85fd288103e604b80d51c2a02546ea80f9000e057c39d8e110b160014025855f0ac2532c7018653082e039c2de8dfb23fe20d40cf8db105660e449088023053103e604b876b0eba1b8c00280d50abe158404a8dd52996380c003815f0436085c104821101ce16dc2de8e111bf603e40dc81e91a5253740aa87130a262fc207cc04b01aa157c2b080951baa532c70180971c2a194c20b91ff106a067c1528db0812f035404a8dd50cca1dac10b80f91492092c1a98313003246dc6ac8311000a001c0af875d0b76092407e8739012e1ba49ee40fd8ede1dac080859d04ee11342ec40f981aa086c10b85610412084407c83d703222fc407e871282031d94108934e81fb03542b080951baa03e46ac82110436085c10483d717e206442d78665000e057c3b286870e7237dc13a879f157e0e9c1d98ab908724d3c3cc40f981aa02540d08dd4812b035410d82170ac208241088095063e233c073827501f22fc40ca85f30e2503e604a831f08c2039a04ac301048203543b2821704120844080811501f20c8c04a8df7073e38cca6782711c3e33dc32e802f04e60014524804b009e0bec07e818f00f21eac8e793ab06062ae217dc27119ee013c025800702be533c70f84170db64a6c214942f02aa165c71780790f56067c49a8db4812b0404191811501aa086c10b820904220bec70a8095000a0f5c5f8845108bb09ac6c2445181aa533c701844b0ee637fa04ac0d506463854a678e030436085c1048211012a11446ff80970ee62fc204bc09501aa54446948033000e057c2dd87390abe154c0dc9353007a11741248db71bf60a741598e11012e36c2228c04b01aa001c0af8957249211443568cf10886147c6fd49578bb6001c0af875d0ed61ba492442fb84e2040413982fb12ae29224b0c04b1999255e10d876f04960b7c104800702be49249f981ba85f709cc00283230602345c1338da912ae49446a580ef12c2394466f82b3058237444b582cb0c960bea4b0c0ef1a7d255e025859f0b6e16f44b58cc71ca112ee4ee89d909fe2782080c0d5097604046ac88cf84e6039a080c24101aa534c08089731c06105c08182750b6225c4a5f826b19e249441598e111b0a34a46d8804f005a023c462d35b0fe5211600a937e897703546fb8273020235720d0c5b1008609ac4b040d581aa09ac10480d504ea068410b8357031a1d747f3876b06a621120d0c75d04120d5c7f381a101aa16c413a804304d6258425d831907ee33b44628d2501de291a462c275008616c4135800702be25846769321053a157c2528b1903ca0ad46ee8df10aa636b401885fd0e1653b225dc0430b6209ac003815f12c2086c3b782df06ae1dac10b8353027636246ec83390eba08241ab8fe710ed068606a85b104ea0d5c10b875d04121dac0d0824b06a6233c4628fe709760c74193895724a225bc692896519d925be003937d02bd259607785f31f21255e3ae820906ae3f9c021876b042e0d4c13a8765042233dc6ec8109270e0e8414482b50052255c69544bb8eba08241ab80d50b6223147f394d30086233c3b582170342092c1a982750eca084468b8e81097638cc18c8df302124e1c1d08289056a00a46a5895792ae03bc22786e51f2112ee20b8d17009e092c10d876f05be08f42b0855f24a20acc1608d4b1ba23a9c01680ef011e1fcc16587fb143a286c25d87a2918b082410b80d504ea0d5c0c6876b0342092c1a9875d1189233e1ab876b042e0684125835301aa16c413a875d04124c840c688c59fce21162f98ab683430354003815f03420ca418e8327108a09ac6c0937d1b1121161358d4e834303541358da881ab001408080e706520c940d08a490022013471980d5057e0b046a58ea7148a09a468b40d599be394462b883f0f6a09a41ab884501aa345a0d0c00501ce0ca40d083251c6623141ab875d04961dbc10d82091fce0b7c50648c5857e0acc1608d4b1ba2178475341a186ae1dac10b824b06a6039c18d832502021d7410481a103221ba465541a18b7600141258357118a1ab40d08dd910ce233c15982c11b5a17846f848cf8096) (ReplayFast.packedGroup 6 0x9c0738e911c8216ac4b082730009001e06a8097009a09c4013809712e6233c0738095000e057c10b85610412157c684818f1a2e084467d85ab0ca6154c029870b116e19ea06ac027012e25cc0738013042e1d74104876b19be09c416082731a12063c68980050dc20d0a026c24b04361dbc16f8027012e25cc0738013042e1d742b082090ed6013466f827107a609cc684818f0dc20c1a026c013000e057c0f480972976009c04b88cf01ce00cc13882731a12345c67d800500961acc64d40278026025c003815f0ede086c02681e9004e0b042db826704e609c466f824905be004407680171b92035467482a105962d6206ac013012e009c1608273000a03542d2804b12e6337c138882104ce333400840d5804e025c009826704361dbc16f85b70582092400b8dc904e60014025800702be01340f48cdf01da004424880e7012a39444b38e3b1b72168c329841705421ff2013c449012e09c406a85b1000a167c1eb8097119e0254133801102d2225c41e8c57004e259a0b4c5b1000a012c2cf83d7009a06e404b88cf012a15842f285e30d5a1604289815502d250141084027812e233c07d80e71c6e3944329802681ab025c139809704e2004c1eb800702be01340f480e7000a03547538e631a8e344c72685a300a2267206ac0050b42012c04b876f07ae0354467821b0abe0684138824904ce005c00882df047a08fc12682fb033e1fa42fa85fb052e119a17dc835111e315c71b858128f5093602580950ca619d44b3851f04210686009804d05660f4c3b7821b01fb0b740dd40d58822104c71b404d8342035404b824d04e60014026809704e6001466f827105f633ec2c08e4d01fa34bc1578d2281fb039c66f8e51012a259c3298417012e09cc00285a30096001c0af80fd092636e471d82a30ff90bee10d876f04960b7c04b8273000a012c4b9827119be2084073800702be1a3c6668d130c960bec07e849319d2340c15194b085f7025c13980050c9609c41048cdd141a0abc9f9837906da0a965d58bb1152e31f45b8424d8ede086c00982b305ba001c0af82090abe154c33c81ba81ab035407c800481ab068412685a301a9093604b801301ce3a9c11f82bf1a96291417d423f8096025c46780e719be39446dd935718ad0686003849d02bd03560d085db09fa025c4b988cf012a1154231882112ce315c41a883f1082473c3da8211012e025406a826700221bac0fd946b02721a5c32b42118ac2157c67694cb1a0906862ed809712e6233c07d865308aa118c41082670022009c02b823d01f6012c209855f18ae239c41a8ccb0bea21743ca84c5011a11c42408d02804f104c04b88cf000e057c24b849f093a12146978e4d1c7600cc04885fb004e099c6c6413b8dc21c4a073c013000e057c39c80e70203199460040e78ce6025406a8013074a0cbc40788d301ce001c0af87390276025c72982170412157c6f2886704e2063c676816301de278c4ed89dd0dde1df438f40e78026001c0af87390276025c04a80e712be3552009c09500260404a678b411be504060098097012a001c0af81011be609c467680f9000a29240d084971bb90686025809712e602546aa802f08a1040604b82730eca084412683a10026001c0af82a50162040422d8cde8203039c01981a1000a04047408dd11a2e394420b80fb047e023c4b4929514fd0a9604b82710eca084412683a10026001c0af82a519be129422dc4a3058d0d0e3258a84854b0014025809702023a046a58dd11a2e394420b8b1914fe099c75388351b52473c0cf93ab0ca20cdc1884101812e19942dd8100849b0934009809712e61d74104821101fa07ac07c800501ce012c15282711492102c1a18cdd005e0f5c69784518b4a33321ebc007092e057a1a1ca49012e09c411e80e7000a53a401983431a0a340c20b80fb012235fc3db87c10f2a20fc02b8cff18ae110467d43439492092c10d876f05be039c0e0815d81de0572152c0fd04f2025c2398d4b054a0bee1388d16854b070401980911d0203ec20b809712d2099c6d4823d0556518a126c013012e25cc70f8d5d1c66105c07d8665189a093407e8d2b29d23874048809712e635740098e3304e233dc017809501aa0cbc40588130eba158410480051492012c4b4823d08b61e8c16487f127564e142058bee849b004c71985bb0cca025c3b282110742040618883752761004e07c80e70656040469580fd1b6a08fc00940fd8082025c3b7821b056a09242c5826705be360a009c55f0ac2025c4b980fd299603e4073832b020234ac58c8e2f1c3e03ec3298417000a168c025824d033e1f9c41a81a119ee00bc4b48a7f0026386404d848f1c39068613880968203157c2b0809712e603f4a6580f901ce0cac70f80fb0ca6105c00285a3009600cc0808db5047e023c12687e50f4625a40d0424d800e057c2fe86031c5e124470e41018abe158404b897301fa532c07c80e700660cac70f80fb0ca6105c00285a3009653a470e80910202386466f8267056e09c40088e2f19ee08f402794568203025c07c80e7065653a470e8091006600142d192cb020206861388cf6820303e40028969106e476c41f87b5106a157c2b0809712e603f4a6580f901ce0cac70f80fb082e00142d1804b0eba08243ca823d00220d0c205895881fb02546ec832b1aa9))) (q (ReplayFast.packedGroup 6 0x1544709429f853a337c1388273037a014c9258b190b1601c414f857907f206a416f820509e2127c0f744f1853a492c020827319be09c458c829f00a601c42c583f9125606f4277c5790212170c57742ab89e213bc23441bd80a60a744a68723037a16c413985f3080a101c0758201040608143ac875705be0d4c9258249002e006415581e112ed0aae4d38297073e165c18941bd929a1c8c029829d037a0aac13b8405080e00f410187590f2209241a985b703c225f2155c29d19be014c1b6837b04e203ac300892f04130aac4bf8209131a0a84841819f20f924be2db8249003235a4497809e8c03014c300898f130e2634157914f033e44b20dec94d0e46014c14e80410d9a337c58c829f04e2101420381bd04061d643c8835303c10a7e029829f1316266c4cb819f21060a8c8a7429f853e0ab481690a51db6067c848498393060a741b48ada93373c2c1518ed4932f41f4151912c93230b7c4958213014a4b8414c498f9e160abc757498d9f0e067c7be42ab853e0aac7a38f5d1d56067c7ac4601855a0aac75a8fb11ea23e4c0cfc19f05ce18024c5d0270546413a4c3cf4b055e413a4bfd02705423d2a03bc04f12fe00bc03b87b5107e22644c390a723fe423a4c3c5c70c02178c2d1909292ff3f2c3008fc6878b190c30342099daa0a84757405384d6099c4c58052816f083410294bd03d5027e2db869480a7027c14e826704d2337c05b897d12fe25347029407080a101c10187590f2224141048053055e3c2c8a780ef0d6a28d44c3915280a7027c133897d0496014a104c3c504123b8c4c3d3dd06a125fe04f8267016e25f412d894d280e101c3c881e0929b0a7457742ef8bbe144471e420985560ab41938fb483f3144437340b784ce092c02e829d0b6e092400a8019016e3814202840714f21a5431a8a6b158e080410182050eb2165c1d082dd062a499a05bc29d141a0a74a5e8cdf04d2099c04f81f9041207e414e825f04ce181c12d94bd0b6e09a404f824b00ba0bc43cb85df05ba006c56d8f910d2a25944a682ef016e2c92104cf691dd2438c86c8fdf01de1694a44893300a2437c22490da83f3096c12f829d297a099c04f81f905e20fdc2ef8f9105e646120fcc2ab053a181c4bb8f3505a21834104832b1ef5014e7c38f8900a63df42d0864b03f200c44ac88370b8a476c7bf8e0708923e0a4bec97f055a0aac7bc494d929a3e1a4b4c9690c6925de4be829f05563d5204fc29d04ce25dc04f92771419027e14e924b0b160fe42c685890082092c02e80d3003a008c04f82e3080e10143ac8757040630d4933497784ce010414e897710d2262c06942f1981e260c178898693170a7493b8aee930f0bcc828498393060bc491149859d760594782498393aa0bcc562498182c23fe23cecee90f3a437a10dc24b00ba086c1a5845d0b390f1617982e713ce0f14512497f9ed20abc872497d9ed20a84837497b8a7e2cea4bcc78d0e7d25de038924a92eb411ca2987f092e7083410281ee87771d843ab86e2877325cc1dd83b9167d25ce63183c516490196050806526e124ce0b18833246601ea303c7690eb601c4075860714f224c4371420987e616cc49989650c69067e30082f319a10196050819f03b6019410449718b8e41124b7c04f00ed25ae08488b6861b0c342ce4969924a057a4b3c78f1bc5259639682d692c31e3c341495f85ae16724acc5a51959180602785c70062169430049578b4a334a497c3ed0f1e22dc49746018e8e178c1728600929b1ad47c54937924e025a49ac1090051093e2dc824e9247275c08d89ee92234994a2a490f921248b2486c1b30a61239e382852c91bf17eca3448d392521672467c90709e92316011892a815702ac0538174916f086c18948678c261202410c7050a65202e0d9847d015d1ff60d880288fd706c43f4c1ad00511f9e372869906251e8e0b087d88f3f00b4a1c4797840a4bd23bac3f1028a025a3b7c3770d3e14442f98b0a8ed752cc3374765851e06c498682dc8ebb0e44471469780ca018404b4675856a2aca333c5a32395196610e865783a6025a329c4f724b6052c09546298dfe0f2c3a045818152025a2b0c69f2531157e37883b120e5147e11b81a9079207aa270c37f0325131634e850b0dd1019e226846309f1001600280668973001449b448f800a12e2239c00518d111c60028da488cf0014894445d800a44da22dc00523a511460029218883f00143144411800a2d5a1ebc0051eb50b3600282cc877b001432c4343800a248a197c00527b10bee002866685af0014601424d800a31aa11fc00518dd0876002894c82eb00140ba421b800a4c9a10bc0052775084600293c4841300143f541e9800a244202dc00500b5068600282d6833f001446f4169800a4a5a0afc005121d04ee00291f881f300148f840ed800a2432073c00523cd03560028774812f001410e4095924a1b92029cf4b04d23aba026c3bd18ed012e0ce91bc804f105411e809b176d004e15a83f90023162c92540078b261a12002c09704e6025c002826700210016013809712e6039c00982170eba08243b5800700da013c0c7804d19be299c16082b304e60014370804b00a634f47468dc301de192c20f40538ac21c4a026c217004e082404b897300da063c073875d0ac21dac02680f90275013604b88cf005e) (q (ReplayFast.packedGroup 6 0x389c01184a1093e49442c6834907c20c543c792ab20b2499a1a4c3ed06961d5c201834886970fb47f38203072a03541a583a28ac31e442b04349865e0d241d143f980a6299c14e89fb07f2490c713801d00e21e3c975805324a21624132827706f62c64a88895d0162014c1d28ded13150fe614e804100a6076403889fb07da49442c489c707f20de411c824d04ed271e1bd8433071e368c71343f980a60a744f2807124a2162c1fc89fb2a2224144c189c70792284c03bc07112fa2f9c17282cb00ee3b72509c2f305ce287c5098c7d1451271e0298071053a24144c1824b13ca122424f84a12a2202c41f092d913f6014c1d2897d12ee262c811864b138d260e516898305ca2fe45e091c1155128b617982e7143e273c8e08a1294532aac54e8aad18e62a7a511c02301c9286e16b86850b121aaa4fdc07105c50d1e1a5834704ed03e602193210b160a5c9a5802301f1277e7b982af2229276635380d4872b1d841ca835092871e6c4a149d5822600a2304c6090e0616721c5c38b0d4a167231bc69306ba18da4dfc597053126f655f8c590a0231724d6c43b0bb117fe2ff80788997132c289464194be29745158c73147513c652b853914bd135e11689d4878b2cf46509217195101c614e83c509e21904038894d0eaa26b42198237248609dc12e84d7137a1a0c14e80eb05ba1e5c4df49bd853a03ac16e80e1264624544be81e119f1135e14e80eb05ba038402980412a2249440f184d703c225f4151d07b0546448a4dcc2a31f8526be4de82af1371190601e82691c8a0b6a038c4f1078a014c14e894d0eaa26b413b825f135e4fcc100820505ba01c44a089130c8249641f049af853a014c07582dd041a08140708fe71c4e1d5c3c783e1074626bc3cb89c98086055a4d7d4d113b1231697392748c8303ac32089311281213697283a30f531c1c2ce44f180a60a744a684f107921ea401e826911891ea614e894d09e210cc02983c9248621344c7927b046e1d541e287a9135d21362dd8d19109a09224d7c29d19be26bc4df8155031a0504187897d13920abc8b88f2f0d1e276e07787d89393276c6cc49bf83c225f46cc49af853a337c63880528f53253414e805309e20f244c78cdf0866490c1e28267118a005c14c8d1912fa1e8e4d787a3055e271c8cb47a39f2a3ecc0cf8eb689e325343aa83c505920a7466f89bf0f4609dc01e84f1049208142cf93f310ca09dc04581e10f520abc81f90f3006a48ac41a91cf208e258622690fc8f533d247b58f770f523de23d1c2d304ba097c134894d137e0a7466f8755078a0fcc02988650f464c8c2dd8249002e0e644b08791091e131446b496193b2258497547a3853a253413489bf19be0f144ef82af13921e8c35685250dce25dc22489b28f470abc14e8865137e337c4a68755078a2764975878f12fa36648b88f2f204a1a3c07787a293bf0a744a6826910ca337c1e289df0d5a14944bb81291e8a3d047a18ea91e72169c3258d5693bf272414e894d10ca26fc3aa83c500a62764975878f07c225f41c88f7b13b73d9c18d8f4493b307844bb89b09393253416883f3008627160948239043926fe4a6826706f209c41e289c5055e0a744328cdf025225dc4dcc9b9137e3b140cf9006938f41ac8b8819f1e5d27161e2894d04e2099c1bc829d0252219466f8977137b26f44dc49c381de01ea4e0d3db18950e1e7a08ea91e760e1c79c49bf9e820abc81048c58492162c03888c5053126f67548f39033e3d024ddcd9913620c8c85982af1ec1263e4c7925093733cc41578fbe89e300f413484f1049126de3258fa4936b3dcc3598f7693673b14810900d070e401a4d8cf35055e3fb24d7d06b055e3d4a340c455095503fe2db93bd01fd0f164a6829d268a16dc0298b190492005c07f86810e6626b41e28cc31fcd26b6133837b01d60b6a340c29d00a616dc124801701fe1d54a5f8a790c6a0b6c16e859704ce08143cb93f303c21a044be899e81ff027c1e580fe934b26944d5499d93362674931816305423ab24d5cfcb05423d024d4cf3905423f1a4d3cca1195214fc59e49a5a3ea1ad41508f44933f3dec150907a933b41d41508f7293373cd41508fc28d4f1a9c351859c89773b5c25d49978e0a26460d98532862f165c18b46138c2603524c7c58b0af1263636586d501a9262e6528b3b15aa327c7068c98930f35a416d4985822623da4c1ca3313be4704536498198fa25b4516497f94ee29bc44589f692fb25f469b8a5c92fb2b7c179811c92ef248c17988ab16ed24be395873301a9180636786df01a913c603882de85e32614156c16713010a7e05280e484130a7c10491510d6e4512104c6b50d7245220dec9250dc5068e0bc8181012d02de2028407040a4c7a029c053037a082493b82e280a70ab40de820924ee014c14e80b70b6209d42f9932103e6252c278898312f902de15681bd041249dc029829d04ee02dc01e808b034625f4124858b00e2264417842ad837a082493b82e300a6082414e924b112a022c03885b10b16167c5598b190082337c0de927705920b6c4c882f10c020ab4871903521b21ea62e3864b0f51180688f912308c6108c37386b315b502de05b83c505bd0a7e87390e30d66437a104c1bd00a60a74139827119be0a7c30085b7297a09240f9801709e2372410444f1816e) (ReplayFast.packedGroup 6 0xa74139826b297e03fc2f980eb05b6283448282590692266c0db82a3024a067a07fc15300a60a7407f8aee8b7f1a9c1a845418d4e4ba2296c0a90a81054e00485f302a5107e1f982df05b6107c0708398872b16c413a826b26421e5c16f42aba642064a0a9c00904e6054a0f0c6a706a9054e14e80eb02a6002402985b104ea09ac99082df05b608141098797129a1d547f387590f1e13b40f082ab08c20022155c05313be3e0427b875d0d0626ea151c29d141a16fc0294153801209d40a94259920a0da497b415384b20a7450681530a4a4bdc9f98203001217bc1bd843304d64c84204819f036e0d6c4d8425982a600242f7839482a70024139829d141a0964975878f02a61d5c3ac852d120a002402985b104d64c8496e92a3033e0a8c1e482aa854700242d88153120a014c14e824907c219dc1ae80171b324f7468c92da84b34bdc2968905053a283400480530b6209ac990825924860f240a981d9054219dc1b48c730546067c9ee854884b34bdc0db82588a5b0024139852c8b7f490c1e482ab02a514b6004826b00a613b644a925085270a4c1b48afa85270a4c55544c59326367c47d44ad954e2fb45fd4471807e064a233c3a30e061ea2206c96317c9100e2d8932087ff1da43ad86e4872b4944029434b8e061c1c3cc43498012014c17dc5f124a101de3b0807685c71754371869f04c90a4e1ae8a9c80ef186435340718e123a22004c077011600241a4807105c64bdc21993f306f6080c0db829304d210240cf835b025226c2149c00900ee01c417193f304060dec219808b25ee02241a481b7052609a41ad8409033d002617d80770112022c1a4807100a60b8c97b890524860f2c0db836906960db414989b1001209a42a4429380a60a744f2829313723fb217dc0770112022c1a48071053a0b8c0a992f7120a0bec33b8369072a056c6cc439580a60a74149951105450a4e36680a107920a4a1a5c07100a60e9497b8905036e067c1508303159a28821a4c29d268a01da1a3c5c70b8a40e2198c79109890bee138807685cf18bc31586a685cb0d1c45b42ab98e60a861508a4105ca2f3a150c2f305ce285212cc369136107661498295002e0cc20cfd2350805054e75182f305ce289207cc8ab15a901de4fd8053053a03e41e4807702a60dbc25693210b1a0b820a9c9fb01f201dc14e805319be0db413b843307920aac12c851308d104961b68433120a014c92183c9053a16dca5f809f0c6a09241b7859700324bdc18a8369133a4854289407780e227ec07c8433120a014c92183c9046e07641f6829d00ee09dc1a4824b1b4e260c4be86831b3204940c6819f02820c6c1878f67054241b2092d32103aa1624126407793f60fb402980f9248601c4219829d01d610040ec83c900ee0e5c1338cdf06f224143d1867714263a8a03bc9fb01f2490c14e807106f2014c21989050792337c2db94bf013e18d468c8a1300ee260a07cc07103b227ec1f68053053a03e43c783cb25d606dc092836d04ee098c0a9812913624bdc1b48905081a1584157d4e3003249d2155c449257a06f669d91fc82a7014c14e862f0c561cac30389d8824b0a744fd80f903b201c40a98cdf0f1e4bac0db812504ee092c0348983055d049614e89fb00a603e40ec807102a6337c3c792eb036e0fb41ff8267024a26ba0dbc34b08cd054e4fd80f90f1e014c39b862f0c56054c1bd81bc82a703e402989fb0f1e054c1ff847104ed054e4fd80f90f1e014c39583ed053a03ac06a807125d6078448283cb0c560a54317873b03b2337ca5f8249002a005c00c802b090e039430f846909fa054c04b81b70a5a13b417d86ab0b7e0aac7378395135225644d542ab85e60b9c3c0834b143e26044e741538556054a30fc4490972235c350859c88e301c448289fb25d6092c4c144679cde0e5608d927286932b1c1a443879f4a1ad47d440f9853a014c1f089fb01f20e541c3840d0ac20fe61848c00872b0dbc4e484ac870f01c448280f9070e27ec1b681d9072a3a8c737867706d21a0c6cc439585e60b9c1fc867714490e1e4fd836d03b2014c14e8de90b6e52fc04f863514d60dbc1c38791047d0e1e03889051a32067c1a58ea30cee39bc1b4899e833f26944cd40f99caa07644fd80f9033e0e54356852512ee0abe09489b3055e0e1a1cac07103b224141ca897d0d0636641fc835d080728cc1728bc087f30bcc17389e7144a187c50f439580e2241414e80eb03b227ec1f6805307fe10041bc8983049604944d7834b1d4619dc1fc434b85e60b9c788419f80e227ec14e8ac706920dec0cf434984ee16dc9ac419f80e2241414e8e5503b227ec0298379130616dca5f809f0c6a34644bb8077069626aa07cce5500e207644fd83ed00a60a74034827708020dec1bc80eb120a260c0cf80f906920d2c751839507f31e8c1cbc2d724990e5603889fb04ee0dec33b890486970bcc173864b13ce289495b8a1e824b010c2388125108a288a07cc29d00e227ec13b837900a60f840ec83ed072e03e44bb89ae833f39540ec89fb00a60a74a5f809f0d0625dc4be89ab1352067c763434986923a7c7d8434985420abc85241d980e227ec1fc8053053a01040ec836d04ee09841f68349046e031c485846686930a744fd83f900a601c4a88856101d601040ec836d04ee098413183ed0d9a)))) (q (q (ReplayFast.packedGroup 6 0x266a620c49d03e5266e620899b1ae640ac332824304ce261616c820d042626124cdc5b713360fec13382da9887083410281ea93370e041218267104b20944cd4c418b6e010c13382db05b2300c3b486430426038c81584f711ad10365d094fd081a30d662e8c9f15a30bd452c440d9d362ae455f92c115a10bae3e68a8505d61032618c25f04ba24b4972891a981f303c96f8267183b0b640dd4c0f8c6616dc021826706fe1a0c0dd8c0385b6232416c87690ec623dc08486bc8aeb4b3c8518faf0aea45aa29ecba110be13c429e82f516752ff65f1812b121604241aa499b91920b64109899b11ed2fee1f683ef0c7129a6048882a8a7b14fc29e8cb918da0bd45344be197c2035220dc75b08352fe65b384f697eb05dc04b4bf383be075c04b4bf196e647f25f1c0171cf52f860b4864497bb02bc4834bd1a70e304433693c2979b2e8433b8bc198c2329417a8a5c976f2cec5928ba985ea27ba5d2c90b06a919ae37e866a974707047d54ba198c6329c5cbc2f514bd26be3b189ae9723305429c8c1c961f2c3c63183a718812e163ac8b84971706ac2974b858ec21da41c54b8383e2069c48a4b738cde52cc4714b6da9664e82437c66f10de238a5a5c6330d052c765a583af16392d9e3b087690eda0e2a3b5c76b1af5187664a861d19452d8e60b8c8f18762f4c64b43bd877a485259bc91525252a26544835b06d22dca4a5cb3712952d7e382853496af2d5c1b383591835033e0678c8e96af302c1ae8c609493013c2e38a488d6f1adc35c8fb280a7014c0f8478b91f2206c2ce404b8f16012a5a4cee901de3da235dc7831aa61e0c35d4b47968e0ca418e8fd2968f400418d90c0968b02940d14b43806e00c475d4b418df61cfa59fc005012e02940144b3d921201aa529ca530c492cde06580c5166724249494581814a1602598c0191b1d2c8e06680c712112c360bc8afd865e4dc257dcad706ce2afa57cd2071ee52bce5928c5b0a7a318a571c9ef14ae14f452f4ad998c619dc6304053a35e014a566d44f058d2b1600f80e502192a7e54f89cc92e317144b84aa9a1a6448c38c911a953f52445004a9d8f7e000a545ced105963b6a544ca8906ba2a6223ad44508ea27b253cc9cd141e282c64589fc94db00d4a574a6b8bfa52ba1b5c21306d513c62788a588c1310ec304838a94cf0c841958fd094cb1d842ec4a6384462772526c231044e272a458c5a9116248ea524d2830bc528b606580c5124128a611c87de943f4dc4011919a942b081491f48af887a01aa28bc517115d284e35383528baf14ac2eb88d6869f1a9c1a749b58b4a16a488f492f8c561672368c031006e3ae2363c9b51ef50b9e173892e8bdb17b436886c702be0b5c4a849fb89323be24efcef50e2a3be24ecc79109d106d69fe879b03691cee1d683c318a50086010873a92ef165c4bb484789b6211a31cc639164630b24e7c2870d4d272609b8c12938f31646308503157d0e4e5e58c96868b0d141c980969377328c90e8c9493731e1c3bd8ca293671b9c34e8fbd1616093a426c1ad109926c6382853090870ad416c40778ed201da1dec8430a25043e18a8b9107790436086810e935f096437d49ad8c660b9c392806f01a926ae32591629353039c09549a5856602da4cfc5bb0dcd184e5c882d68c1f183c309499d8992385a4cdc30b06a9264e43387d3047d18563c889188c231854308898c931f0fc44ec498b8a9e07ca4c1c71b038e2f42370c7610eae1b824c0d44f036a539a4becb39166a140453e49778b1a18d24b6c91305bd25363b087630bb124a63538920916f17ec1ca48af832e47546c54065a8f201923edc50112d91be600487da878b1be48f54343846a0d0a1dcc3b907890ae615c898e912b162c49440dd806a0372444c0091a1d2196004944285ef002417b42ff80120bfa17cc00905f11d9615a88648e3b089c8ec409f856e027a380c0e10ec918a63c786288ba752fc38e41438286174a03ec70100f9214e1c8858d0566162ca1f8298908b0224041802882d3092c0b4482b806246723bcc1a91bb5148e1e4852288571de4215480d846a2d7a037c00900dd1e8e014830d835a0c32266c66509991dfe0cd93a48ebb242c1a8473b98c60f0c5924709a13e3c8c8c79165101a4182383c36918c11b961598cb0861b0c341d0410f821e025a346d499265a22420d8c02303621a32366c6cd076a0eb461846cd96520e9c58e46ab8efe4b8c45746a597fa2efc5fd8c7317990c36145830d073d188e48384f68c3f0ad492a8c008c1702a414d46078d3a2c2a2eaca8b15320d945c5438b871603521e2c3c510a62e322d6c3b71055155e2498530899b198c089449185ae4d22238c7630e850f161db83b515f90e762ab83e2872b16a4444862282d301740b4436b841602bc4854349874206b445b839c854712444a9860a85430f1463042598d4a26b20dbd2870a69067e266812e831b1624964415388e21f7a092c051009e411207fc17701ce011404b806b015200a2029c06b124d0026004827500a503ae11489f280a7002413980090be6002414e805301fe03ac1ca405382a600242d6829d141a03fc975878f0c6a165c292890500a61d5c3ac8379047204942ed83a504d652fc5d4818d2546067c0a0897d06260dac1d182a0824b1a5498483cb141903fe0a9800900a6) (q (ReplayFast.packedGroup 6 0x4c924cec3cb1cd1052e0a5899c81ff060c07f42e58eb20b922acc759143513162c684c4875315641d4461f857e187a32cc03f0cb10a8e01182a2938b0fb44e249c186ae2702563c03112b1284e39181ba9017090c391823506d6050c0dd462d893205320d3c62d142623a4131892c829b2d840a681a707270db4150c00916ee2e745cc8c7d16d1069e0048e05013e19145028b7f173505360d38b61158e16dc24e86330c5a0adc12182c3054204a420284070c8a080410187590eae0e840a68b7318d61c4c27c8d9f101613dc03484c7089a112c1c9414d97e2284c0a68ac104d6098c46b4989931209da5b0cac715de18cc150812900422f046258369176d2b1e24e8b19158e07cc02183ed046e2a6a563c49d163207cca5e86330f26315c15b862d008646d42db81a70256506c0d2810917f20e6c2df8713156e2c3c86f4a9ba35e26a40f943bd877a2a6a35ecb8d1a4e2eca322c4071d0a10122f5c00916c228441768bb2897f082c1098bdc80372b1c4bb801a878303bc278436b924e07c20d3c1a7297a0daa1decbb516ea31f45d743ab87660eac1e08c3686d70dac1de849d097e18bc20d878f0e821bec2f5851304ce096225fc1a706d60ef424e836d0c3612840f98b77097e00245cf8b9d256e2e621dec36b07da069c7028407080a1d643ab8201040608144bb8ac70b6e09249a2809f0036005400c83a1062a1184a08436b95de069e24c81a68437041427d41a7877a0a840d392770251069e3198793077a0a84318862d093a118c2308487094209dc15b804304360dac5ef825f04ba24b409491af17a2069c16e80290ed21d8c35e436b80860adc150863318de092c15091af034e32345b688e91259086e55b8c790d4e098c1b5864504352dce14989a79dc60bb451a43bd854218cc24e84630892118424384a114a20adc13b824b192a101c20287590eae080410185330742144c27d83bd16e618246328b83134d3256150849d14a212842318633004206ec63c8fdf1692248a646c24b04c6097c5b6436b86d60d42644c06f17570b6c5064b8794162eac17a8b86949b08b45264c8786e62c22640c2e1182205142284c7f85da28e263ccbdf156d2d9e3ac8b6698e308c49bb4b47968e508a637caa5092a439a636c04304392ede7ef811b176d31ae88b922921bd2fc65f8921498d32ffc1b48aa0821b0434187480b8b3a10ec40541a7834e02ba251c4a305412c0e17a8b0298cf399c0f6480d8882115448e406b901a46bc0354c5789320a824bfc25d12fd311e12e891a98771a843294bed8216233a4a6c94d0b392cf68ef91cf032e4224823902891eb046c47a9224836706cc5af4b1d81122114555c285164112b625682cd89760bb454242a184e20a820f5c2cd03d52a965ff8a6f8cee53da521cc4703e5236646492e5164115a616c856905b5182630488d914dd12b62568a43154a2aaa521c4ad17da3d324f0c20309f5202e953920f275e084c0a7880a93a7029403180e4854309cc15047a3a89e02b43d149d1967a00a2150c2c1054123664fb8a770292290a304c9d113a631f44f48333146d0a8616182a10e460a841bd8608902b070c0e38ffc8e13319c8a4901b063e4332304c2a106da2c7424e8a510c66186c1ab870909b2182427e82b704ce11245bb881513c2269c9128c4c902b2ddc61d88f511b2297c56f881498772ddc47a811b1d62315c0778f3129723cca304c35705422c7424e836d0e12294431686310c660fb4234843b087a121c49686a11b3e0adc1338243132e1314590881f0c120e4e341830f18d230ec4d38a810a0a0e4c47a4c3b8d0631943204b51919223ec5904609a3561822590c8f705b125fe169891a8e1318cc3418a510a261c4c23492bd056e31a43848b7716424d9c5a8922512fe269c6264b5195be19dc7668bea96430c3c188801f0b26235a290c2370a4127864bf89e091b323644ee4b1d893a0a841f68043025208dc8d789a88e771cec5a883af16410b3e58e83ad059d2e4612e802897072ddc5c88b8319452e468e08b909707305c6398c3a901b2e0c4064c698e12319e633832b064642e2633cfd506423fe2632cc65259e3fec1908fd6947f29bc4e9ca71146231cc51f49d193a227844e98c7313c53196967832b064642ea46cca7113e623645184aa589fe14145524c579e7603bc75e46bf8f061afa384cfa91e4603bc3844a2391c20874511812c98a748bc16f4c4d9d8203bc79f4c4b95aa275c17a8abe9893318417a8ca4892b125423a460b83e249f43054c478256041c0f8482b801620aa150c2b70541303e6058a2b05ea3062150c2c305412d2e3098684933730b41d68b2485430a844cd86db16952db65ec8aa117fe470443b42a185820a825b1d28f299a164c410466d8086099c60142a193362d8c2db861b089218cc24e82a1037519a60c393e685432dcc27e83570486099c4128c0f11920b645b681f30cd219b41068213004213ec1d0840d0a220a82607c18715912d8e60784490c66127424381f3004216dc30d8b630a22090c13381bb11920b642c9820d01c6265c1cd840c96c713f41ab824304ce06ec4ad88250286232416c850d0b2608344cb839b05432e84150853d26ba2d8a607c5b706ae04540c3804304ce300c4ad8bd91542142c5f787db0c6623fa4adc95b0a25266e0dd8c0f0c66) (ReplayFast.packedGroup 6 0x16e40fe893f0906116422a844109f2014c0958a9b01ea08dc1aa835116162adc3428713222a444c87b91011de619448568f730b4217ec20985c500a20244016805e86ab099c2ec835502be0e02029d1b5046a06541338052968319946408ac88bdf1e342f485ef168124fe54880d107b215448da91af127e18cc238932f058e17cc135827305be0d4c8db88e5268e2d7a15dc7590575298e1ec8a6296bf182c14d823517c52d1663381f292bf001c2dd895e962b15e458a491f923e0e0258ac52d03d92c261dd873c960302443f1402b90ea00ac67a4af18db64ec227acd91265a354222dc4f909ea1d643b0853308b52b9e03f891494f71e6c9fe93a094e324543894a658606375a4dfc885106221aa2acc6830e521562468c505045a23440b64967a0ca04a2475c30f0622008c4df45958b9223aa238c75b08e110461ea8966836b0f240da42d180fe493a032c2d100c90ec64848a7a854f048c0908029124e2d120d1c1790246048411a82a68153162c2cf818102f206140aa84210152048409181a314ca0a9e53d801d014a0d0c20841a3a97a108405481550b3e036c0c28f2f054e1f040d142a78bfa036c210883f114e48ac01a8a7103c607947868f29054e1c6c31341a382aa167c06d81851e5e108405481b903463c34153859514e207943a28f290e362e7a0d1c1b9084206140aa81e30012165453840a982aa167c06d818515e2162c0c0817915fa29c401a922b106a20fc41c91df0f82202490f80090b6e16c479780a914ca35446c8926b0e160e0c1d883e115cd02a60c28f2d030e3bec05481a326960b4413b40a98a5a02a4786829705920fdc32582f895e3114c06d8d1495cf3c3406d912e94f70a6414b88f708a129c675b80db1f29299684980db1db9298e2a881f280b3016407249419282415c8ba4a4b89320f5a509caf10a2527862a8874493bb1d6474549ad948a44c237bc5fb0ded26ae9558bd715cd173e96c85cf221125967d1918b23123c74522917292a30e7c3b086e115cd25360e08f9292870244047909691d70b2c02b88ea928317142e4905c8dcb1b941f1486792ba219c39e45d3925e174a498c1d517e924be3ad87630e7d24b60859430923b39b4373490192a21c9c09d48bb809e3ba2421c2671085202e78791551f1e459c52291688ffb0c9c18c90c68ab3156406a441182f2039c0d187fd08211fa6125805d16124a8c12640078b12001a27dcb6709f51ef63de811e8e6b0c8c8a845a38d1e168c8b785a722d9168e2d085a322e11cce4d591608e4b1d7c9a846f78b4e33ba33dd3fd0e690c5e1c88317263918c62d1863080f740c403d46318d6619ea316c39f1a0225322f3c22114c515c63be85708ba71cfc5328b408a7b42440478f92897344ac8b783212185102e48e894287af09c404f42e780de2c04506414d87ae283a04fc14d013e102c39682e707e226b2205c7250e5a01a41bd86cb08150b9e173809f029a01a425c83810a7a52f466b453d85ce01a40a685b30d0a197c331809f09720e0492d896504e601a49aa88ba897316cc34283ed00de2592173c09f029a1cb439b85b300d2112436d86850cbe198c1738aee881701bc50683f301a90b9e1bc840b13c2144a0a6c09f029a17cc29e809f029a01a41bd806f141a0b9c37f8267130d0b9e0378a0d07e618020a6c14d06f201a4577414d85ce027c1f684b9029a1cac39980690b6e179a25cc5d30e2608640a6809f00d21cac39985b704e609242348015097210fa2e9c513013e0534395873300d216dc2e985e78c5601bc1c542e780d228341f9806f013e2d84173838087af002437b8bb0813f01a44bb8d7307ae01a44bb85b704ce027c4648a0c89af2dec5d643d786f20dec316840106da01a430d800907ad08ae1158c5d0462135a1ebc40d237e0f5a29ec9010aaa1a6c317892e881b2da45ce8b9f18e62de21ebcb9d15ea2e6495b8b9e81ef18c407b8a7085c725049f98791040a0b7417142a395ae0d6c58a8c25181205246154069858218cc03440fd926224941eb406981fa315c151808b00d21a0c28884e7142a0adc16e406981161fa434185110be60e3c92f924f056e0e84a7292b900d24f3a151c80b18ae03f415b82431ae614f4094812b020e0a8c69685b320562d7c6b992550c9e186c587840c8a7b315c405864f056e03f46b992550b660b0c8158665188218e4696849d0a7a179c870480b8d0603f2186c023061a0a6a3f4c99503251dae2d28cce8c6327745258a7b14e103f631980fc8aeb0e6ca1587e8896b450c85d913f22661dcc825436b896a3c1a0d3c12b2836086a07ec49901fa18b43918c57011615d49278a1503260b0c15b82430c621274243836b09ca02bc47081a7126a0e6c31c864116ae2d222bac0fd0586127431682b704861c8c62b808b0c620a74224846104ee202c50982c917be097c4968b7f00422d1c5e6876b0a7a15d25bfcc57025a4b9431c8bcd16ae439a25ac0ef1f0903f662b86330c3e17cc4a080fd0bbe1274327861b096a090c15b85b7058607cc01081bb1862097c12e8487132e103207ec61f0a2204a42f98941093a193c15b82c3235e03f25b6c2db0375239e168829e8a7b121c473853c86d708d409191b506d602040ca4ab3964e0eb4617461f8be61b9a1d5c61f156506be1d58b80833f06bc0cf4a1b8792))) (q (ReplayFast.packedGroup 6 0x9d40c740cb8a2202ac02c80cb19a905d605580590a221b642328192815708d402c851106fe064405580cb846a0f348e692a901962422055c51100b20dfc373815b032501661bf8123024214440d483ef046a016405286e302ea02ac04e81eb13324ae434f830904de247437385b90b6612aa0f5c3ef03521b8c0ba8059046a14440908123014a02748d783cd143602ac0f59335053e117c1a583ef03622b2c2c985970b1a19941ff896909551b8e0f5823507de06a42888121024602948d985f3053f1b9c92f9259036107ae11a83ef035214440908123014a0a2466a8e3c814b07a43ef40598a2206a40f3829f0d1e1b8c1cf91b70dce01640f281e7024604840d483ef046a23dc14781eb0fbd01660f3868f024608d402c821112120a2466a4059942a029402c46e387de1d8c92f88190e062402347c1a917a20e6a14fc123024214440d483ef046a26648d987750d2e23dc14f826f24be4f0a2f0d1b70fcd0bce65382f314bd151e45d90348a8b253480345298fd60e7a279d3411171107e5c284f287ef127416343958aee219217fc18116190a4e0908b3080e70a4c039829d05820afc15990d71ece41b42fe82ff1dce00b407794550f6e1f048ef88a70fe62194819826b21a90bfe14980730582435c159906d057e3d9c37190b504ea43542f08269206501ce1498cdf218e01cc7b38b1905f6435c34790d505fe3b9c13490330012192c2e38d970bc6223c44991df239e487c8f18e4711220b2429442ff8526337c86380731ece2c6486b82fb0ca24352039ccdf218e0a4c37190b5006a0bfc13a85b1080609ac77382491fba40cc00b800900de03bc03989330f5e43343dd80bd28aa024483690c90c2e0a5c1a7841f05be1e5c51a42ff99be431c01a86e3216a43541ca8ee705fe29fc7ee883f02c21ed44e14395a1aa337c8638035268a09a486b90330c96365a17fccdf218e0a4ca5f854521ad0a4e14986e3216a0bfc00484050c9e101ca0382030eb20d4454442ff8526430437190b500120fdc1928fdd080652f486a90d70c962e22149c2ff1ece0ad41ca90d504d61b8c85a906d20660b2c2a3864f280e19142a482928a8f0bfc7b3839521aa0ad413585b121822c64020854701a2127c3a284948a8f1b8c85a8c03064a3f721cac547072a431a2a3c2ff1ece2c6486b864b0dc642d417f8f670a8e43041fb8b1921ae129486887450e3631ea2a3c4050c9e101ca0382030eb20d44771439585fe3d9c58c90d70c960ad483685fd053a0e5217fc2ff1dce09a4819827521aa171c14e8547218e126424190d72192168432585e325f222422a3c0351b2e192c03490d685ff00b414e8721056e435c17f90c70a8a43543928721056e435c14e82ff218e03bca2842ff81de00b486082ff21aa09ac81987b30f5e1eec0019499038e151a3d9c04f28cd0bfe37190b507ee03bc016864b13060bfc86888070f7e526424590c88e4302c439090c709320b1a390c29d20da00b407794550f8220fc3dc880321821b8c85a8a7f21aa1c84392c26b20651c1e5038d408dc71b8c3838c5719bd1c1e1eb86e384e23b9c86b827321aa168437190c704ce337c819864b0b8e013c3a38dbb0596225c83687b3056a519c7b346e3a1ae09cc86a82711dce194601885448a8f432424590d08a8b192c2d08009158e15dc72e4529a192253c8364437a25e1ff487a440993ca078c0bf817715f90546471815081fb00dc01a8f4481bb0354247931480570344319835501fa00ac8798f79006a24fc4da85290c6600ac07e81b91ef2037414e800301de118c77c402b805603f41aa80d11ed624fc87885a1053a1c2c0dc864b0c4a229444f87bf23b6000c0778eeb04d2346c81b402b81a203f449f8633136a037454883d9053a1c2c0dc802b1eee00d4204910509ea41dc2a881f3183e20d441f883b107221043e08875243e03040018627001615dc2fb94e7127e446427e83d90e1606e428a8add114239f42a294210eee4e6421b90fa805718cc1ec82c701fa24fc31989b501ba0a7438581b90a8e189c452883d14fe00ac20484631d59151e2fd802b8056154407e83d903e6440ca7384a715b900ae07e893f0c6626d41aa83d90a6e07cc01584d1a9ce12aa015c70b0372145456e85470056506a06eca9101fa18cc1aa83d9053a1c2c0dc84d1222a43bc32880d11ee610242a8910103e6518456e80dd29ce41d2328c0d1127e181c21183d90aa24cbc8da86c509ed153e9a3868503ea198c31144d181a218cc49f83d90aa24cbc8da81f316161c4c27b84a78086506a204c09117ee4cb498b426394ce50b47f740fd894e18cc49f83d904c62adc3c683850c66129c1318ab701fa0f641aa84090dfe1c9c267c0d1159a12aa204c4a704c6134455b40fd8cfa19fc3c683d9122e03448d782c70e4e0a1c07e42638aa210242678513128e098c90a863307b21d149a386650b761672204c93f07b21e3434f86e30cfe134439386fb04c61a7c51691b5081113463c6863307b24eda267c93f1d0e034426791fd04860d5449f8a6302562b249ce826304d2517c46b44cf848618cca0d82450ca2153c26784d1004623a22a7c54f110239f4342465187b22fc490a82b5131619ba209cafb1c421c1a1aac63301a2014c531405f92265122029ca91008a0f640688551235e2d048da8725265e) (q (ReplayFast.packedGroup 6 0x1d0a204c76309264e7c3e943f186aa337a1d8c59709890bfe698896a80b7105c02d405d80ba0bfa1d4c05d08110e2e2d4889085df17cc177437d879637121afc2270bcd076e03088e6807f00fc06981db00ba195a1a4c23318e101ae11a806a81ff05fc07f42e58ed20b9217cc3ef06910bce3be83a885df0dfc17742c1917a03bc43f42b786fe1b9a129c045239108562f886f281c718bc37d838a815316cc03486348143497c6d08618813f00cc915883f0f921f8c007811e80cb038c0329025013e408c05080a8813f0854050900900ca40942d4922b107e1ed413a8ec7013e406c10a826b04e63f043fb8fee842b0284804803101c5027e2318ec701424024032902508c21944811406580d20194811809f1d8e0024050900909423d140f2c0ef01fb169407e40a188ae0284071c09f1d8d0286050849b1e89028681180e30c961684077802d00121a3405041a38b5203f6415948881531944804409f813e01bc1348fc101523f3c16d82cb00122d62054c275204609a47e085c704e23fbc04f800901164d1481285a10c96346c54b888f1132224c8e78809243e224480a894f0592094c1af82f8813f027c80480a901c7126481240a9813e402413a90230c96168400482691f82346c449921f112202862419014813f002413a90230b4a027c812864b0152028407e40a984ea408c04f90250c961694004922b1cba20e42fe85fb243e3f3c80a86250566400438d8485203d027e13a90230b4a002415b82c105863f3c8008f45011e1f8c0e3809e81430ad47e79419113a477c8e78e4704d23f0204fc49d203d0196230845708ca3b1c80d8065013e3fba032c35700da13f40c985f308ae112c804900f00622ee43d5884104d63f0400486eb09b2226a031c20d040a07b202dc24128e501560148005120e1e8422d404980aa4c8c02e84032642162c02487651b06019402d827100c6068c23b805500921d94990858b09dd018e0ed81e303a615e4050805d007e018c08481050526170c4a8406391ee0ec4014892b27e200141fd891e80b7012402a93210b161d940f1857900b611dc08491a909d22bba02dc1db03a6028402e803f0526068c052404980aa4c842c684031632337c991805d007e038c0f281e303b61d1402d8063042a07a41ff83f105260de40bc837d0a4613a41978b3705c21d64490804908be10341798905086e19dc054443789721ad421b445f81c6076c02e805503c6018c1f8837900b605e419781e9007e13a43ac89210526148c1be9323163207943a281eb05e70bcc20643ff84e249da1f8c0e303c6018c10a81db00ba00fc5f1839d9352517c07242158ad207a6133927680c70154577405b81c6076c0f181d300c6015499084032646017401f821504e209a402d92770dce108c0638ae703d224d49ce8ab6842b015499180e303c6076c0319321080600fc06382150dce108c3ef92770825085607180c700aa076c0e9840319be017410a8915000a11a210ac05504ce038c9918b1903ca078c3a28403007e08541ce83f1058a1da45b643f186da002420640e380aa287a031c055007e018c598812c80c713f402a84032646018c071839d87f61b9c133830786f62eaa10ac1e3007e2b2445640e380aa00245494063818e076c27e80550806337c02e891516462b9c32c806308d1015615f80550e46212a04bc5cb193d015642580d100ba025c0bf8055007e288a02ac09704e2099c1398245056a0b0c15f803f108619b446482db1bfa038c3318593060e0794252937500aa085446b430788e21a0c1bf884a81b716a406d4097819206ec15a803f060e025c106810717220b62183c1bb10960ad412282c3057e00fc102818105b20b7448b826b04ba1da43b18da1005224d408586710d06031624f8470812f06ec42580c5007e242415a9369048a0afc02e809711ee04240858307073a09a412f819526f614441f88c0f17820ffc62e8c2d18b62c943248c5887ff166c51d82f518790fc638285570a690e76425808b007e24240ca846104ed031602e81d303b6031448a800502850c6618c832700e50c1e2ba80e309e50b161c0826717f901de03b92e882bf4cbc238815e84df2cac58189ec84331d643b0876901b90856688854e840f436485b831d225d0176103805c841f2f645f784ff17fd017610a892d03ca01743b3875f041e124c254873f19c90856058849b19b601743b383ef0ebe0fc41f983ed040e1d04506887717b253dc16182190a7e08540688bfb14ca27aa10cce971bce0c84712421587de0fcc1f6853f042a0b1471887151c5908562678b02840f02c424d8cdb057e09ba02ec05d04e609d410a82070eda00fc1ce8219032a506c27b85f307e60fb4183439d88c201761ce827126460b0c33a951101160fc48db805d07de0fcc1ff845f1ba6382c70788db1b5d117e1f883f307da38a21ffc3f107e60fb47148df4873b4c8c161867507e246dc14fc05d07de0fc41f983ed10ee0a7c1658dcb1b56371c325830318660ba4a41429f87e20fb41f9887700ba0a7c1818ceb1bde37ac2d0864b0e8d0a7e1f783f307da2f3c8d28bc684df347410783ed03c60e720f5caa921ce438438a90e483230a141698769048624820bac3ef040208340d48c6c8197010ca7285bb1592055c0ba93b08157102c2694059846a144402c80ab0196) (ReplayFast.packedGroup 6 0x6a48d791b508a2004c2de8cdf15c204249fb84430e0618b2009ccdf00160acc006849b0b7a099c023827300260dfc09481a9236a2b243bc89508027337c00582b3001a004c14585bd0f26009c3b087690d4e0bfc029c175073d009e006800b0936337c141828b05660fbc02382c502fe182c5114013808e337c029815702ea4a32006ccdf00160a0c14482b309360fbc2de827104ce011c00686ff06fa4cbc2388745131a1b1422a80130c46083c790401380ea07cc311801302ba009a009c20f2031003624d8cdf00160acc03a828904e2099c0238357001a004c339824f1a8a4ff402d407583823ffc7a181c72039016e0f9805b1e864074077836080b707cc01380ef13f227c4377805b1396058c1b0918a80b727e43918909031e11d44f6821f0d55009e7a88fa11f4e013c07d802f02c616d2009c0270382004a013cf4301de10da009c1f300263e2407789ee80270cac7da9195002603bc25b93fd06c1004e7da80ef08ea0db418f80730f36461a006c49b19be002c15981f304e23b141388cdf00160acc785800d06563cba006c27119be002c1598f0b001a0dec010400da7ba0032005ccdf09360b1c1e6838304e20a740058253092e004c7938edb1d6a3c6c01384831e31004e66f849b058e002c24b83cf079a0f1c1d28267008e16f446c827306ae004a013c60324a6475467140138706337c14e80131ea240b401680ef1222180c241905a80270e0c14e80131f623d7ca6a87ef0ff2009a009c253022a03bc00982cb214214dc9fe8ae28027279c50b8a251e2e20b4417880f0fba0cb4180807108322872005ccdf09360b1c1e68267008e16f446c838304e20a74139801300163b147e68fbf1e860b2ca6a91d104f5002e66f849b04ce0e0c138829d00163b6c5458eb504f6023c01987fb0f7e125c06081c31e4d002e66f849b058e0f3c14e8267005e016c7af902d01de08f402780752132105c07d8455213a058c49c800b0f56070c3ca90a10916250a03ac0ef049e42a414b84552139016e24d82670706337c14e805b1ea203bc03a84410fa901d60478707005e02f202dc2cb29aa1fbc3fc827b004f494c2418f9c802740847959067214a3ec4017804f01de08f4165808f13ce23c413d811926b5000e139916d04ce09c482a8f13009e171c02d802f0146000c1648b7d04a9000e03a9091014609c4789805b005e04541339055009e0024013912d00263e4c2a2800280eb09c4789805b04e645b413390550012009c8968279059653543f787f9032e45642429169038a01d42448f928147016c08a827322da099c82a85c704e23c4c0278009004e03bc7c980a300260e62051d055059209543f787f9014642443b282b5093e01bc4b982de81470b24004831680b709c4789900700b603bc183405ba00e010c051824501860c148ae827104e6099c82a802700b60c1e0248f9280b73c4c8b685c7009e02c46a082c70f56016c8e791b7066e4eaa182d41b0cc653fa02dd0c522da3c4c0278d410f56473ca4582c9005a016c048898122b10a6602181870db6259c10c82c48187401c1388f1304ce4154139916d22e201247c980ef01860a5c9ba9162852f013c3598d412502199a061c02713c2401c0139171225a030c19090c4818709c478980491f2603bc0138273008644b408480c3025619a415b872314ee0edc52740c384e645c48b686b30cd2458a051c04304e2099c013912d08a609cc990858d14060c848628c1102120b941b98bfc804f09cc8b680c30372009c7c980a3056609c4789826720aa0024077804f0b8e0a5c80393212646167c2c58a0310a60a641f183db0dfe0c148b186b30fda3502182c1871976498408289aa85330de41bd8e57141e0a6433b931a852f028c159806f004e3e4c06181b908a6070c8b482970e720f8c200837b072d0a5e05182711e26009c7c980ef00120acc06181b922e2046c19189cd218a0de457440a3814609c478940a38146099c82a40a3804e3e4c139916d009e00b484880ef16fa5352013c0c3037209cc8b682bf0082099c13880d320aa3c4c02487650146013c2e39007212245640178119004d030e139916d04ce09c482a8f130012030c8b182971f260afca8883a900de45c480386b3060a0c1c5ce4297809e0024077802d00ea350415987ab0f5e473c3dd948b01720b24048894f22b1030e1388f1304ce4154004827322da030c8b895110db63e4c077807505662bd493a8017153a1fc4a4582c903b20a5c1e88d18818700241388f1304ce4154139916d01863e4c0249007060a0e6684882cb29aa1fbc3fc8317832e12248ac4305a4a2214c19190c48187114c00482711e26099c82a827322da03bc03a82b300de2bd447680c3011a02441cc91590c0249ec50783d10cee2842061c02d0b8e013c11e80b90f6e473c3ca948b275603d41648337060a0c5c8624075805a03bc0588009212214f4a6a80c30171003618f8ee480073984001400b897201d4005800d0f7a02e225cc7b10f5e1f1c3dd8e1b023d09fe2fa827e89530c84032409387d21a4c04944a589fe223223bc2b10bf60244430932d1151070623b81c503823eb223bcf890386453222fc64b01de1a3222dc45b038a070c7c3445b9746452a09cc1391391079600481e4886f3d0c7ff8065203a1d140f9871928dd10362ce86fb08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c16384ab0242048c14b944e80232a440089243141900460088363046a15441ec824308360a5c0d2812103dd00460d483630aa20ab415e85730022038416d4011855a0d8c2a881a9057a1d1493d83d100fe08d40088b1487e3022c59943d183c6337c25541a986c608d42a881a9266a0f4414783f103de298448a42bd857a114c15e8363046a15443b4875b0ec6106c22e81e303aa04840918b210342121c272445d8aa20d8c1568b1900ff08d40f68849041a01fc951445386c60ab44c380e185ba097410980e101162cda15ec363046a154430682bd279614b4a5e81ec87e31bfc2374363855a00ac15cd24315dd0ab652589e107a215442b98a9107e2099c92182ad095649ec5d542ad949627841e885510ae6099c92182b905b61bd20dac145055905b63c189cd0a0a08b409b83630d26114c22e887d111a14dc0da8a1124862bd408d816d26521f2c33988130c52418c51041b5911a14dc19b871d0a722bd450481b518e627fa22ec7830a0a08b4479445394021e0c282822d11e621f40b844518356525429a444380121e7a21bc94927a90216176819680ff021403f82ac8853318c62c8c5b185a2f4c6054333947628ac52f8a590a7e31d2160c1bb086e00245ac8a1908522a8c11483330f2224641bd858f160a35b45f283c702362fac29f82c1179231d427e8b55177510de2f9833288530ccc29281ba86670ccc5ea8be705ea2862199c00916b20ccc5518e3906f21c8c5f28beb1a660f1c582814917910cce0048b5917d22f942148d6d1a662fac1998b0488530db463e8bba883f1b5c569441980521324486441786ca0d6455843b3876a0ecc57a411d823a3292206c3ad0efd0fde99785d907ed0ee603782dd14190c264c783b90ba2215c489830908cd100607788c087f304a400040e38236000205ec0bd01c50a6605e829887ef02f42064219817a086202ac0bd00a90fce05e89a8814b02f4052415f817a057a1f7c0bd0b010fb605e895e87d702f42ac40dd817a03721ebc0bd083d0d1605e8344854f02f415343c1817a24c2086c0bd02190ee605e8be0875302f45f943a1817a288a1cfc0bd09210e7605e8b3e873702f42f64399817a18421cbc0bd0c1d03fe05e80fe85cb02f41724383817a26321bec0bd0d2d001605e800486ef02f42474361817a11ca197c0bd08b90cb605e832e85af02f416b424d817a093210ec0bd0439085e05e8216827702f409d40e7817a039a06ac0bd01a904f609e8bcb0ace327218bc31b00e5067e01193470d0a067c240410f817a043c0118ac4855f0dfc157430d802e1472157c511161507e63b781f925720abc18681f986ee07e41358998861b0fe495c430782c20002182c0bd07390c0618f84a8844308848d042ff8a06489a14fc017053d0ac61338245048606b2156c0bd046a24da14fc02315550a5e623892a809b14fc02641698c7205a41dc4289866e1e6a108c2111af909ee6398b4c813f070c04f41f78cc610a20f0c2b110c107160c3941a800300047f881c508ae3ff20e2c0011fe2071424d8f36838b078475d81c51ffe168400480011fe200b4241845f1fe9078600084591fe100060f08ebb04d207147ff81f71ffa192c7dc85a900023f1468d888f047b477c8e78e46800307dc7fe8fb90b8e07147ff864b0b52346c4ab8d97111e224c79b8001239e487c3578865059217d46c1420f8b3a0a6c381830c83ef078413a8eba83c307147ff81e10ca23ff20f0c273038a3ffc2d48883107e1ed4018826b1f72013c03c8fdf08c20ab20e2c4991fe20f5c7ef800900d2128479b8035038a3aec07780fd1ffa11840c982ad1399071613a844d08c63ff47f98ff90383171446141ad850623620c7c3e507d62f520bac28b051224a20b4c28307360834279415d893e0fda08cc2830e020e840d68243005203b612e8b2081871ad4032407589b601d2060c6930d7d02f61f983ed037501ee90487f280eb511ca12405b8e4e1cbc0b4402789d65252005c5bd04e2099c0238cdf04e6125c01385930b2e199432f86610cc6016c1aa867d0936002c9ba8129025a2384329815506e6067c05e82b3061a11c41648c5300ea46ec03d80ef1da23c6c77287731e2902f6011829d058e0a7c39885591696517424082c900ea01ec4a180131db63c9c78d85171e3101ee7a88fa11eca1dcc7cc4075a31a3c8482f8fa701de01ea005c02700b6337c33e84970cc252ac32f86650b2e099c2de804700160e045d281e10426289c0dd400b8936009c02d8cdf0cc6199424b800b04e2099c023827300ea0acc3988985053e184a03ac661295611c4163807501470a140dd40758b2e242414d892b05be0834266405b9a8a009c33186610cbe125c339800b04e2011c1ab849b1a421a0c1bf805b022a04a43298863045601d442d89bd161e2e4c5614075a3163c841e08fa680b7351401386830daa0dfc690849b0cc6197c33285970b26125c00585bd04e2099c0238cdf04e6016c1598985053e03b202dc1f30c720f7c78581f71f1201d492340278b7a1a1c24b8cdf004e52ac2de82670d0a1b543a182b3119206ea013c76304ce09cc3b085bd171e1bec22085d88027270c503879e8017125c005400d96ce188a005c49b001a002c1bc8a1b0251002e006800b26ea004a005c49b19be002c159800d05060a24145826704e6) (q (ReplayFast.packedGroup 6 0xd0c00894f68a0713dc5ab825b037513d6045823526f613d227bc08b09e609da27ac08b09e64af413b44f389e60de4699840289e706ec091808b08c2048411a8273249e029427984028687050c1a144f384d60a7a277d3db138200c2275c129124600041d98a01077e27b225dc37f0c3d11162c684ba829f0eb422240ed829e22ba00ac01501d9098e05c826287631a841d844e9802e06fa171c37b05c5136e3d1894e80d746d403540bd8c5602f226ac5a52951134e15484f4899f1e3458444c5801216521e0c17f078112ee2cb86650a8112e6507835d13f912de024800087bb43ec35990fe87b70dfc341429387ba00441ed41d381a2031c487823503a60a4c05242818b4a0a02170d2af0d460b82257cc9f05ea3172254c2f518b10a96008812881bb053400482a501ba2d6a0a6c0090299037600480dd05da2a1c63e8b52892304a4008827c891f16242c9869b12390e6e2f4839a85cb4f4c172439395de0dec1bc839289172e745cc8b6918fa2a3a23ac01108a511ce0048de1152d11be0048b8688cf125c234445f84e64c8c055445d96ca0bd45b8445380121af21c6c6f106060ebc1c64221823604dc3498303267a0882222c19b26dd00e60c985990072243a211c129002226ea20dc5b90d89071602181c483df042c33181ee880335b45ab43f99ada1a0a14cc5bb05310f66096812b002226521c5c5bb27610a06140935726e50c9e094860501550c961a48025165109fe9e98129015503f628589b308d102e6193832500c9014632780b716e500c60188ef308464f040188ef308ca01a488a944d00a23dcc24d82bf0912127c15a804921de437c428911101561c6c01b88b080a301a488a80311de6014422c90ee80a300d414e923b1072487c05c838b00a2440424291108173186c0188ef308ca5132028c035053a48eca5788390bfa487c83a862505661c6c86f403180a200c458c9114806302e487780310b5248ac41c921f0012014407e911304d640ec721844b091243dc88088df12e902e624d80518012014488a806901fa444c02891151ee600b40368af904d6108c24e8487222244041fc809115ea02e400887b70d2a1d4c8ef90751b8209fa028c0fd222601b457c805121de5144135903a80a303f488983d900a201b457c80fd2226115c9f690ee81fb03f488a840108821944877440181fa44542ed806d21ee11a4522920481fb01b4004849921de12847b98af901f90fe60e181c7015652fc86f43d9888a43da1e8c9230c0a0bd407c4399890611a21cac2b326450d8e55b838101550d5645583f886970de4094434596c614ba196c9c7150a0bd425d40618066070c0304309948a448a055c3090156125c7f040ab861202ac24e8fec81570c24055849f1e6902ae0558feb061200242428fe50bf600d4189c64b295d0c261848f3506260cb422b84831fca3fb40048feb08b2168475c802d08bd0cb624c831386123cd47f08313062a3ae4077832d1fd609ac1848f3500120c4c18a8eb91fc2121c7f280910f3e1ee42c280ef006a25bc7db43139fc23fb42d483091e6a00d491588371072476c90f80ab1fd6192c1ca85e2815711942258eb901563f8a184cfe909363f842508fed001212247f285fb06263ae4184884f0e363f7a189c27506250cb600480fc862b01a49a243139fd611347f185c508b23f847f683131e6a00243258dbb1126487c1c584891fc90c4e7f585c5197e109a184c65105f63faa172c12900c90b160048b9a84771c9c39780d483f30d2c92f40758b8a01d202dc05b1a5906862c98661034209920f7c0431802004409641b180d24c8a0b6c531025e34b438241598012100201fc0d1007d04467de8663241d043e44a892881bb05b44fe40bba3724b3c1948c4c80c312bc3db8d8680bb09741a1403f82f20604196805d007e018448a40ab81de35da02fcb030f89005e33280bb01ba1cc43948665002e08fc46240178cca399c39c80170e6e19fc394810f0222244c055812f1b42017c1ba95111b3606c49f041118cca0d8a072c6850d3e0dd41b1891c81bb043c2dd8665079e0c54011873924620c4439b868506aa544425540ab8222238c05585cf09a9017e332839102b2008c02f40178e6e199400b83cf062a006406e40178cca1cdc06e80191bbe005c00a87392a22043c2558011058a16ec9e081f904761184a7186651cce1cc439482e503de0e5c184891304ee03941a241f983f21a12162cd9b0cca0c4c00c839881bb16ec39c9511021e12ac33287310e520b141898a7b00461f4c06e42c5821e544439c84ab0cca1a143328e670e721cc428584d3025e0b14a718399879e49d2087c4550e6219941cc83110e5216e4087823f0d09043e22b866507320c442dc87310022244c087868516aa1dbc11d4399879e337a1b1c5f326910d563988992858b008c24089930b16067a00ec015003a007c052945e8573105c4de401180220ae215ec1770685024e6418092855b320c8f9429b990650520ffcc8303fd07f664187a683eb320c44341ef8e621ca406a41a982760e7a070d1af009225ca008c0e10056004492181a903de010c2dd934703ea0b120f7c0e10056099c07081a9002200ac5f1867d0cfe18cc1ec80cb00922394163805f07320e0c14d8727118d06a60688a6281c318cc11a835507b215440688a5103fa) (ReplayFast.packedGroup 6 0x10f4653847b017905c60b88c9e81e70d9c65240bd8a96527426392b51206082c37e84f90eb21da405e873d03524cc42558469016201b407940cd819a031c1f84295825203e405540fd836a2b5428585f30c0e329c078867324be327c9e383b706ca20bca198c77104e326429b8c8514b6052c999938108d62114358843101f908b62f9837b066107b60f68ad5045a08942dc8011194e14e464c881b0d0d089630f835706f6317c2f98011194e505c417882710e2296c1db86e127f231dc64c85372666052c9c08c8508d6211406c84b108620e620a7c011194d04de0cd8365044a0ed409b8303067e0ff43a4874b0d86053a137c0d91909094e49e801d04a509b6359866681c70f0c07140eb86be293407542638f1a17bc1c242618252248c055423d8a6e05b40c74211879e4a320f6c08b042103760a08112812b0cac7ed401b949601a49a2823d00d2025424e84a1003616dc155401b80d225dc2db932115ee09849098759046e21240f68b45041a0d4400d80dc84c300246ca82e4847b01a404a85b70c5638143c7872b25d601bc4c782a0812b193c04a861f085e36da04ac7910b6e0254197869d0be6262204ac12303e20252091c791024502563c8809484670bb41604211803a138201cc01d046a4aa401c41f180d201bc2f9806915ee1cb41cf4005800a10fa0f1c2250a763a920ebc6990ce1017e137805f13e907568d38bcf05d229020e9c0430397055c00e8ac8836f4dac4e79368832306449b441b5803a177a0caca3f0d4a0bb45e14067836a06dc15f8275032a09c404582690b1e101405b840704061d64560846300ce12b40e541b788c606da0e0c759158106de0ca81b704e2022c30f81b5048a09a40e084d904ea074c77190411ef644842e38dbb111e225c420883d0dd6109c87f844721e9074e13a803d0c9644845b98051089a0acc5a841cb8062463c3258ee2838309d40ca81c10e26192c8c741c19dc62a1401841b784ea06d45aa8271011609a43aa89470382080c5608759036e101a0e0c1b5011609c413489470eaa09d45aa8405036f0acc3899291058106d62318195035e09d413886e7231e00245cd808b04d2226c83484d9128e113453c917905da489a0d7c64b0589043e9b48285021d06560ca845922e1065613a819504e2448c0248fb5006a465c231844d232207048bd419588c609a48358065232211648b8803704e209d48918281232d05ce178879c82cf10bc1d881ca81e3142c373409b8e2600c202cc4551f4a01647bb82711d66099c7a7809b06f20dfc2208f9703760b2491384d9237603c425781731891026e2de8047049201647bb82671e9e09c47598fa500d2026c7ae82b31f0e3ec422084971f561c6c62581631e8224f45f188cf0845026e7d885fd0882120c7cb8f9b0136131202cc05908b23aca02cc06d08aa3e940b384551f4a11047cb83570b7a011c24b84831f56312c0c9924f142a007402c89c504a6055c42f8f9f1ec60d9c261418f94b227bc29d8a56830b11140c54183845a15b4906840c82f33b0c0778f408263098c5a34123924a1ba2090c26d1639033e00e894a814f17f4432823d113902963c78866811b008c5f6406b89fe4f4495684a480bb0de4699403f807e019400083211fb100fe01f90bd065601ca01fc31f0e6900760358cdf003a0dfc008868300d60484091817700ba075ca18803f06f2060c1b9818709e608d40aa8469000a0e7448a868f001202340d78d951f16004c786406b8242048c00e817700ba075ca18803f0306061c279823509460b1c1ce846680bb00741bc806b141a0174035c01d007e060c0c3823518ae034413382c703e201ac0d5844109a1017600e81770242048c11a88f7057a01741084059868a4ad4410403f803a048409183c111ee0de40dd401d8242048c11a803f1a66007447b87231fce079c0f183c90eb60b7493d893b268612aa00ec059007e34cc2798121024608d4024932119be16242c580a703aa0f2400e80a5052a022c50a91d711ba02ba053d407007d016601f80590e4501c6170835280b30164090803f1a660f24990858d0fc1016601f82351a6607540c284f326421624053403f807e13cc02c8511056e048c0908da1052e4c8a02cc23509e600fc067848f00b20adca7292b900e2161a067c511007d029e126827680e309341688264807f00440388c63002204c40ca803f09ea05e41a1868314de0d9c0e9912280e301c4045813109fa033a038c195046a022c01f813109fa4dec1198011032a15ac27a813102f20d0c27b84fd0116048409182350a3a063c1608c59148e2d5c348823104c206d44938915054e029c62a86a90c7e21e40fa82f305361bb462d8c2d036e46b40384233846616b20e9c0692979065627a813102f20d0c5ff413189ea022c2798123046a065423481d30906125c272893b236900fe27b824b011608d42818517007e2cbc0ca91d7006204c48dd852d0462148c6498c59182621ac34983408a4713fc6308523183514b662e8c17191e08bc291c801282d00fe28b808b09fa00fc067c2351942317452c937b019d00fe27b803f09fa145c28184f50116004434184f3046a147429187170e2a21ca291d0ff1df644845228f7a8a3b291c63082310cee4dec2468c588a2f022c00882350a2e13f48eb861c8a2f140c01884f502f2))) (q (ReplayFast.packedGroup 6 0x127c24484a1229644eca49914e83a347fc25b41c990a609220dfd34707d906d6375904709b20b320becbe3060905ae00e91ec82af002485f4045808a06d411a81bf025a055c2dc818102fe110422b84990936120c92f848f02d6014c1ca884c82d74c8c0bf8181091e368424b85b90402094c0b6823511c201140ab92b902fa08e41028155071e099416e8917056619f409e863902d63c1c899914b148a3e120dfc1b5030205fc30f41b586fe14440da8459032506d60df8045036a08720dfc51108b228520dec243048a096c08741ad833607fa0d4c3df0c7200020c1c129083e02aa0b8c42711063ab20b7c5fb0ea252620b5cfad1e4e460c048801282a74464325911a82231a740884127824e49c410d851280270024009414f8012192ca13414b8e0a24320a3c009173617ac29c8b5a826f2a1c17689cc826b18e40d6849482674f745aa8d9a824307545e38c7f03aa30ca03fc01d00fd044e0898028823b042449a811387de2c8207ecd33280e04a207dcb9b16b6053450282ed150e322c5a940f9802235b45988dde81e713a470281be81d7156c16d40df8d0a4d1c33183d6812f06fc68c8096819b04a40b940bd87a62762059d257016502d6026885f05ea063a059c9d11212044a054cbd917fe12345f74097869e2ada043c74f0d7501ee04b829d08ae3bac0438ead006a01ec24e84851df23bbc2d480910bf6109c3f194ed106a06e438591e51a9214542a9407b812e01ec0348ef880f7115c043861b00f5025e0f88ef908c200c422f9323032609ac76480090be6115c2258eeb1dda226c2d492cb09b2188203dc07b0955021e77581f11df254440248ee90da2002491d8839243e127c77a871b17ee1224777407b9d5a120c77585a90b5e186c242807b183e20d442e80870b9a4a9433186651de23b7c6e7851509a1021e2418eeb0b523ab42428ef5183e20ec43a8835108201ec004861b1d92021c3f1800f08c2112c26880311dda145425986eb0a863bc428081ef01be02aa043cead038e070c7748395015501ee2448ead006a16a4769826b00f63b22030c0fb00c1020652c84af00ab01542928433009a08b40438081166a25f45ed887d102e1e1c1fa8abf06f6025c588835b23de4fd403680a88103149421983f5157e03ac02a822d010e04a408d80808153092c1c740978eaa08ca040c04d06f602ac1fa8abf05da0b042c787550272025c2808bdb10fa21ec3e7920b02d60e9400480ef03a207240cd808126ce0f2c5cf409786b6304a043c12907ea2afc59c811b06f602ac1ad8c170eaa025a040cc0502360d6c1bd80aa80ab0fd42928abf086603ac0268a5913de1e1c0438a5f0a7e04a44918055000202a452a8081078e28ec199818306e213f40de40a98a7e1e1c1fa8abf0a02060c51d83c70101021e04383cb086627bc2928129124600041df841d1409021e2198525147627bc0948923075a00041ea80818012281202ac3c313dd0136162804d18be021c6528055194e35b471c8c9f06da2b5463e8c1880ab021c38580b5009a317c0408b3b00aa1c8a043c04d18be020459d841d0b1e329c02acc9f078e052461e404d80aa01341b28ad480ab013407983570a2212ec1ac8c190ede1114600404d80aa32440268ca5015220bc4388c9f09fe05c2026c08706fe0fd452d804d0f1a022c27385110c3e285416b867f122e527a043c0b3010e3292059cad500aa3244040816f1675015602a80bd01661c2c05ac081023a1a0c09480f900c902ce05e8ca5015220a43c2805515aa0f941fa829d14b6020459d82231342268c65380cd149604a407c8381076a09bc1aa83cf187a066c98881fd016602d409981350f2a20d444e84250c4a203480340cd81020a5205ec055010f02040438ca7052a2b540408b3b06ea04a407c8c19076a04dc00083cf1879021e385804c80ab0154043804d993e329c040804d1675021e1bf850f0be6181a02aca5b01022cec1118ca50f0a02a441788710f86209c02a8201193e14340668c99009a15bc65385370dfa14cc05e8086819b03f464f4055994a02a441780811676033464f8055009a329a02acca50f0a21c464f850d104e1f0c52d80811676088c07e8c990ade14dc31980bd010e010c02a40fd90e202040f18b3a819b051c28694d881531e140408ba7167502060a780a915aa020462f805d058902060548ad5003a02042ef8ca48103296c0548ad5193e08c404085370efa26fc2b740a9993e055405480cd01fa34cc16240fd8866329452d82290022329c2b8887d0efa0db44798c18819b2a14116885a8153317c1b28a5b190a08a40aa8011194e0edc9e38c77048e201441785370a72329427e885b104e32642f981ed044a03f447c814b0152317c52d8b070376034409084ab08d211ac21886b08103020462f801d06f2033403f4081993e0fd400e82350022020464c91ed01a22bba040cca707ea296c11893f90a7221e443d8885103a22d4418800917364e5c5878c3d282e4e0c2074055993e12ac0408ca712f608d406381ab1716132402a4081828e1bf4481949d270226441008081087a054c25e84f9128a4aaa043ca5b190a03640a3846b08f612c4a058431058213e45b381a9010e17c423441a9828e13e43b0847d0286106205eca5b190a036495a8147085e10b43c5870516764e0420c853f02ce) (q (ReplayFast.packedGroup 6 0x3b84781831d283a11b478684d91dfe016c91740d3813a009c00480f91d5e00d40699372819b0554066400f8012021400780f91d5e12147808091093a3c2c09b8426801f3ba4042810f1e1a16ec10c8097001e074c09492e901fa14445ab400f81f23abc04e80270b4a307c41c921f106e476c41f87c10f923ba40878f0d001200d40008eb106361f8c6c38ee1001e3c04080811f090e1c2c1b4814f1e15043e18e8ee103a607fa069c0d3090a3c02069c0f91d5e024409b810e810b034c00081d31dc2010c04b8085019e3ba40958105063a3c342dd8683092216fc05e802c81a706e4004809d004e169407c8eaf022a07cc2428b011e01025e77480d30002025c08b80d300020024774809d0b760c6c10c8ee10cca04043428011055e4f4a09bc5fb106a20e48f2921f08f22fdc28a9434822f034c004817303262a3a087c49d1e15034ea5e80d281f300242508f0b0092027401380f9056a3b54325849b1dfa2d0c53540f98942034e785809d035e009a04ec46104e63ba41358ecb1e0a02740698f0d03de112c7818eff108e0cdc19c91b71dc1034e04e80491d5e100c78282731dd209ac765831d1dc2115c22580691dfa3bfc78584270b92015c41a8841239e12cc12b82891e0502761398ee90002025c2f9844b1dfe07c4785827303263c141358ecb08ae3bf45a185a9245620d442091cf0369025e1948f0c810b033c0154061857e0e4c01bc2bf249616342c5858919be0bec58c80492a22021405580091736127c2448153018e027406990f3220e00dc51e883523be479407c9079032e025c16482cb00224aac444903f181a018413240f9857e01043ff84750ec9034e00481af21e21bdc88240c7a24606bc890409d8e160afc17d8b19010a00245cd849f19be01042448153009202ac38a90f3220e00dc51e883523be479404b907903920c8c85940978012065c6c582c9028d021615f80850082025c00880d3013a1d94925858d05f62c6402495110772019c07c8329063a3f640d78fda812f0afc04282692496162c58c80412a22025c06380670ffe03ac07ac5eb0cee0532063c085012e0afc037800904d201046448a0d022e07249ce892a812f0beca8884630dcd021615f924b0b120bec02080492a22021404b40b18eae484c149409789da002404b80c7166602c4506847304b60d6c22e8a9e816300242198a8904b605341b48d9c812f01bc0048b9b07c6034c606886904ca15841b7814d06d204da042c2bf249616342c48b190082544400880d30022027460684ed093e15cc955886904ca0b9c030c78f01f2405a016c417157e0d6c6054027804e438c525914f010a00b489585a904e2099c7848251209900b604280b1004e438c525914f08b23c2424b914b005a07cc40a806122a21d1438a80ef13f1018601390e31496021424b914b090644ec016800100c245042dc8815016207cc22c8f090836093c36d86d502be45143a1859102c60f143358a7d004605040b340619caa0182016c4832276125c8a5808508b23c24016802721c6292c8a7800901de05ba042cf870912021424d912a810b074425b9083004e438c525914f006e48ec41a91df227600240cb82cb04ce4132013c0970002043c89580370346009c8a2923b106a477c194915101ea3c240ac8f87091219d4004913b210622dc042893282b3043c89581a301ea186c0588159036212aa0acc10f2256068c04b8001006e48ec41f80f51e121f042428159229503d604b800106524544087912b0b760c6c85e8027228a05940d1861b06ae00f4134815b01ea3e1c1638161090a02b430b845b125253740ea416181ea3e1c087912b012e0004194915102b60a74134904d034600dc91d8839243e20fc3e0883523ca473c30d913b09560244a3894b117ee526429b8d490c9a0bb4377871f208e15ec46a40f5821e44ac04b8001065245440ad829d04d241340d18037247620d48ef84890cea44ec8439082804f086c0d1810f2256025c0008037247620fc3e481e308b60c6c85e81f31f0e0ca48a885bb0cca0584a6e811f228203d401394950d0a157453e4161812e00040b082088437043c89581e31f0e068c6a187c103c63e1c242913b0122110c104c4631e11078e24f914b0346043c8958097000200dc91d883523ca122489d80b103c6454433a90830c7a362c8a085150cde0c6c85e41a3812e453c24e84a10002116c7c38487021e44ac0d1883f1065068e04b8001021e44ac89d80370f8200246c3410f88aa1164784809706ae064c00081610936000424b845b03e629f204bc097021e453c78480491f0e00b400480ef0412452c0b7913b0906068c895416f80923e1c2fd949902de1f048a088a703de160c8a8420980923e1c0d88497225506c678480ef001216a42428a692275043e04b8f0900923e1c24c912b090e44ec04884430f8220fc0d84097812e0c548a74097812e09a482680491f0e1164895844d0116109c89a94d1106a015c2e490bd239e232a04bc46306ae0ffc00e8269002200ec8a2810f264616ec0f780971b4206ec00e803b06ae0b6c1428895036e003415c410f86ae1b9c1048adb17fe09140878ab683ff0ca400041ed82c600020d8d2010b5606c48a841d58f3645020e8c4a1229e16a433a915103aa48840e841e39f0e012400085ab23fe20e490f81d58012) (ReplayFast.packedGroup 6 0x186c4ef85fb00923ab4359863105fa22cc769921f12760784007407b8bf610540248ead01263bac03d8441019607bc77b8eed01d23b7c77885a10b8a1e94120865d0fc903a60498eeb092e094c2418ef51de2338c77740ad89363ab204bc09309063baa049c09300363be2049c09701263bea04bc009012d024e0748043084202b40818e4b0125025e0568ead006a025c77a923b1072487c07484210206228c0c18092812f03a402480971dde17ec75680f5084e3bec41c921f03c204ea04bc42101d2124c081804302e23b7c04b809282e303d40b88efa81eb03d40c640938126003a0b8c321027704ec00740ad809203a2049c0f50842040c2d481711072487c75680e9031a3bec0f085fb1dde02b42fc85f70bea15fc38b8ec9008620d48e78841006a013419092c31dbe1e0413b85db0b62112c4948eed0f3607ec77884b3012504ee0048421020603a409d81838566100c3258ef6827710840818ead01d229b42bb82b30806067a074c421030604ec756800901d229b41358577033f135477b413b884204ea0c1c1831df6063603d8276830702ac0c1800f0276040c15983231dbe0e4447581d90eaa0a4a0c1c32b015504ee055813b04ee01ec77d82fb0656003a09dc0ab02763bec195800f057e09ac0d78ef682773bac368849f2a223bd4007800901d21c6c52941039da63bac756808f0bfa0aa42138a6d1c6a20d48ef82ed0e1d03d602680e98c9609ac77b40d989063bba04ec0170dcd01d61e786ff0231012e0c083a08077004401d801714960aec2f7855506f60dfc3c689790dfe099c22485d3048a013407482f509d500ee00b801b04c5005e33f80110f1a01540cf81b9002e1ce401d818d164a266c1df81b516b900ee00b87390a6e067c3c681b901aa01541bb869d0d3604ec1c1823f0cfa004401d804b09c60c9c63b818280971a6c34e803b00621ab409480f5251e23840aa90ab21ba130c72790da807700b424b803b11c2022c46b403b8bbe00b200bc67f033e1e340dc80d500aa0ddc00d869d0d360e0c11f867d00221d0c1d28017005a177c0168115251e238401d807506b2305c60a804b162101d60128a47164a302c62c8c5b03620fa409f819d0fae07f406c8c54802f01540cf81b906ee006c3c68743074a004433f80d50d3a1a6c1c1823f0cfa19cc01881a10346045494788e10076005c62d8c0b0afa30b41e79320802f19fc0cf81b907060ddc3c680d50d36004402a823f0d3a006c3a18017006206840d1867d251e238401d813b013a4464857910b020619740458ef500ea393c87c403b8a62052c01d924e813b004404e818e8347004402a819f0f1a06e411f838301aa1a741bb801b0e8600c427181a1874a04a4193818312fa02ac42c811b034620b45678817279206841e78d0a831b06340da83b28373015433e867f122606ea0dac23f01aa0be41458924833f1bfc02a8011033e06b60c6899a833f01540088729035a00040cf81288363317462d84c1164906b602a8011033e0f42074c12901d1068e61f8ab083432ae408d8b1a833f19fc37d876306fe0e6c0dd825f0b0d06361d383b5163501ae3c1806a82e7008c204416f96ce367a002c20d000905a652582c6822f143408b408d8da63d5a03dc27300f5006600c808c82c301fc2394015803e0052005ca4b0015000e5258002829b006c3fa410f86fa0682084c19f0d0503d608485e0818f0e940b440c18046083a043c35d044101fe03f837915dd01fe177807f02c22bba03fc07f280e2bba03fc07f09fa030203fc009010e05cc00d807f175e11bc5d687550cee2dbc1ae8683018d01fe03f80c1810e01bc04584e3142a010c00e82dd07c60f841478a2880ff030403f801b074a021c0b98009011626542c38d95018e096c01b84b90462432c0d78434818300245cd80871422114c5da8bdb0eaa21f45ba88bf06ba3654060407f8a6e002429f8af500c201fa043ca0d00122e6c5ad8161280e0e9429281a309fa022c0b78af5021e17ac38e887b116a14fc0a680f5085649e40d7808682df05cc13b8a0d003614940a68009173605840d6801d06de1fa40c680f502de031a0d1c1a3035b08e450641a382e6022c50a924f032609dc3ba824d00861624124417388c233520b7c00909720d741768b52821f089c1118a0a804b00941a4810f0649059e1e8800082cb1b1c35b838682c31e3c8fb401b80d200245cd801b09fa292c5778a05173201541768231173a0b043aa8b691916312c4778637173d006e034801b15dd057e34e93ae82b319841dd414f804e003c32580ef1f11051e33087a88283153452841378326011423440c3818602aa08fc29f1192090c1d8411784720de404591d6821f08bc4f940f988e20fda074c60513360002069c12129ee2ffc6398876819b2c4c5a7827b163d026e289809a813f0f9c0d6409d85ea013204bc2b30391003e0078efd012e1264785400f801e292c7858097813a0216013805b8c960132007c00f1e0a027401380f91d5e00d49b9883b10da20d442e8ee90d7200242d28cf300b63c1c04280cd021e027c28485071e1a00042b185650b7607bc0e981291e063b8492788c31b9e137426f823d0b8203a428d85190559016e0078f05013a009c07c8eaf006a4dcc41a885d1dd20a04765809701a6033c62581730086074c0ef941b07e6)))) (q (q (ReplayFast.packedGroup 6 0x477c8ed800d223e40f47bb87f320ed018600d830310ee34cc09180a108f6018405b40af9ec240bc6e690b080cf1fac1d140598016019c00b81008083118c00585bb008219940724041801609c402b80210b7600f4134804080a303cc02c86ad00ae008400585bb04e200f4134808b0082014455b4041869a0d3c020820b042616442cb828d01d602ba079c0590d5a019e1c5800a80b3015c005827108c60164045827501e6019c231800b04e209d404e810081e716ec6b680f3033204ca075c47f0b39032637287eb07bd02b64d280ea80b3015c134808b04e20164033854900a301445b982b301d5019e5ff81bd156d01661348271039e118c005827104ea02746d0805704d2022c2dd8673003601641d282b305b638a4699812327e61e441e380a1043e1ba434580ad08f601841f4835b1502019c55682ed13c5019e3bd8abb24ba2354466887103ea48f431d8aa680c3032403082ed00cd02b60568c07016f2c4c6148149184502b61ad8a8315da2b940a48abc80cf28c4517938d13d101860648bbf177a4e3457f40598116163c016405782b6002a006c3470bc9002e231801b001609c413a86e7001a13bc0458269035e113402b8a0d02c203dc164803107ba0bfc81e405784e209d437380f909de00245cd81af04d2116454989410e6645d482e805700c205942138835239e095412b82c9066e03ea006c463001609c413a86e700122e72005c08b001a002c231826904e2091430f81bb037a047c01cc7130159003601084630036002c1638275001a019c1ea83d3078e022c134827101d6187c01c89470e26026c02683290fa100e601c819516e6098401882ed12c5002e045800b0566118c1348271016e187c6998405080e0b0402682030eb20bb4560805880170acc0068463011609c430f81bb050606f41b180ad07a2002c026864105ea1f32006c08b001a09a401e8271048a04a46018d330375003613481d3007a118c1598271094e2f8c122861f01fa010405681bb112a003419640c18c96030207cc00904d2101405b84070406070407d40f780121752060c0c1295d03d639883ea81d3165c4a98480814749dc05140e38086129c32940cb86f208cc4914037806e49da060c57712b1016651a826080733b8c14a400b807200aa002c04901c6292c02185bb264603a400b80050e721cbc094812d000e4d1c16380cb02fe039c16a80c0800b03a400b85bb0d0a03a40058043074a4c8c33280e3025a041c1088a4b04e6099c2dd800501ea07bc2c988e102960a6461d801704e2045401280b504e619cc525835712ca191c19a88110fba07340cd819d1871002e02180e301d204b49918665020e08440f785930b7623840a582991876292c1398267000a03d400b827108d2002c02c8965237606b41b5405990be016407b80f9038e2ea49f540f9804e26b400740f78c8e46ec0e380ef001d016602d805881eb0f54360878f0cc203e2002c00501d30f6c0718128800b005c2dd804301c60a64094830d025a153c003817f000a039a071c0110d061b2c00e829906ae010c219941b0ca6045402689b90102312c3ed84a914a9037e8098fbf201a055c7e6400380061dac82740c9978a0bb451b4087a9ee0ebc090404192160d32010c0d1004216ec15a8041057e01240648087000203a401d86850cc619940718267130a037a071ce0503760f4400a890901c503a60108101057e0124043800101920ad40208c010d06198c2c781bb07a20054484837f01c7022c95189d4810f008415f80870d060eac2c78638810f0afc010803b010e037e05f81bb018b1e3c0df408785860afc010803b0b761a143328663056a0104024898504ce09a406282dd0f2e038a010c2b5057e0b0c02480d101be008401d8021125e021c071c0e905b60f4420982670155021e625804d03760b046b6899d05da0db451d89ef1cb229740438a2a8043312c026802101d20b0417689ef01c6297a074c56904ce191206fc2bf0e46127c06f82c3057e1d1402681bb01d206f45ab81eb172e318a074c2b5037601341228041057e0b0c024827304ce0ac442182db164223244128b0f041a25cc3b18641004e0bd40b985330c962bcc8a640df85860afc3a280490bbe2944010c02102cd028ea0380a28097007402540d98a6e13c40d589b081970b5c0df803b180102f60a891fc815b0e0455b80308147193c2038759024d02260ee817c803300c4004808b089a022454287131526102c0518245003204c472c826905660bb4053c11f0581006600c93be8147091406f40898012022c2268089014e14dc018809d0dce497c33980a310b626ec05680bd137a0bd41db8c7717b21d3407b40ad8062216c13082f500aa26f2051cb6b02be08b405184be814f00c413f8a930872153408886e681273de40198f6b0ca23dda03dc03300f6024a04bcb67275d024e22690e904d240dc02b846521e2118c00d90f30b4217140188009035e192c6dd80a7111e224c8388841239e487c15984b30d5e07ec44890ed05920cdc875879b130101ee22c803381263bac4fd80931dd602b401980f51df500ce04b8eef00f602ac019861b01263bac2d38477001e125c77a89df0386134c49d8ed280f7024c77580d900f6074c76f407b81263bac03d8efb0caa032c22b8ef68197024c77584971dea1154018807b1df6) (q (ReplayFast.packedGroup 6 0x99c059802102aa063401ec1ad005f003c0138001005e00f47a581e52085039e03480e7026a24bc092c153023d039e2d1800b001e009c000802f0006192c5248651208502ce00592df033901e600592df04ce090c12281550882067c01280790ce6033496380a90256061c33280b280f301a403c813508ce1d1203cc00f004e0004092802f12e201e43da88991b76039a0cfc00b25be099c0cec2b31839066e15986e50ec603da0c7c3a5186a01344028c7705ea14dc0c791bb099219ea060cb2518163184616830301820cf202bc0570581016602c82c081170b24045405185920142051c0a30581032e16480ca815b02b416040898592022203ac075058106661648aa481a70b240694195837a0b020bec2c902f9044e08982c0823b0474160412185920482054c2c90151064648982c082330464160418d85620b0200ac0150581031e06382c0830f0a7c160405f8592017a0c1c2c905d506064c282c082e70b2426d4171859231a20b6c2c929ed05ae59082c082d32d44160416792fe0b020b1c66d0581058643782c082bf2094160415d92da0b020adc8950581050e0a182c082af0b2440f40bf859202fa0a9c2c9037505461648aa082970b245ec414985924fda09fc755058104ee29382c081330264160413392360b02095c9170581049e46482c0823f0b7c160411785b20b02088c2db0581043e14882c082130974160410584be0b02081c643058103f614382c081f70a1416040f985a60b0207bc2dd058103ce12d82c081d70c1c00740e985ea1dc2072c0e50155025e2168441012e1c4a073d04f22a609b48a340d783da003a066c41b002e093a058d3670581027e20882c0811b090c0aa8239280e4bac04582b30eb61a2416e808d0fbd022e0288d0b00fe01461608b7704721494028808b0cf202c40ca808b016208e433c811700a2149402e80cd044e039c07480d7013e33146288cb71852066c181835d0e19027e11380eb189e32d4613819b071a04fc04f882281d714fc113867701d63114603835d00d503ae33b8c730abe13fc61040e994e628cc53a8c731481039e17682390cf2149404580b100a21902066c08b016203341768a5f13ee27a463989ea816308e40588c8681cb00c40b1804081834fa41c440b1801a1eb2052c031001a02aa051c191036d02463538ba4811b00343cb404b93ae2abc17a8ab4801b012c006846100d900360068049030e04a40088393048a02341bd81bb0cda0ac4159844908aa061c3678043034e0dec0dd837517c604ac1ab801b09fa0244521854d010210a45878804812308140ef891701d212aa046c18702520e4c0e9804b048a010c0e28273001a0124289895b07a6246411b81690eb21d6c4ee83f3034e096446989d28097099c0254083a1fe44841848f7a80971154025405ba1f244647ba8a452235012e02d8043010604a40c0821d00fe09140968107061a4724135801b001a168c024804b09564bfc026825f02a626c405a80a50279012e0058033008604a40c0821d02aa09ac00d8049090a012c0ed82c900ee03bc00987d90122023c84540779ed63de47bb8f6f0df23d5202dc043010604a40c0821d00fe091409681070a2205548e4800b04d611240e9800d0092016c021812903020874288807f11c2472400d84850096076c03b825f036610042a9405b80364bfc12f825b1362016c09e8d6d1db23e4417a885e80b7168c405808d00b63c944ed8faa811b465418e90ce810709ac00d81d3001a01240058043002200740958105011a0ea40738217046e028c18c8027040e003c0f286510105028e0f58ba0811b010c224801b009213f404684ab03ce028c0f381db02ba2bba046c043003a04ac0838be328360044024811525fe096c24291af074a0234990858b09024ff40588530811b34cc0168c35189623fc40291932801003614c81ef2646012402183d900d2041c00681d300860a642dd821907b2008c3ae8105020e11840058277264602340608687132a043c0ef8128818301a439c823b10ae00d2006c0230b7611840b686810182003408440c18d0209f424040b7998232d43ed8aea815f2b7c52e40618a9a0182050c02516522cb42468b26810f0db44a340839eca0c747da407b86520c5a036c00b04ed0186068816a80b30f3402bc283006901461e38722809f14bc12984aa8083002c019403da916013c2ff403580420b1a00cd00b1d7e400c4ba8fba801b005c267400b807a09c4028806d00f6543c01e801b00da09c4028807b04ea26d4134805700420a7441b91db0016192c0608d1b006a3d22005c463003609c4028805904d209d441b91db0032002c018903d221a1dcc22690fa8017002c2dd800d0d8900f600d800b04e201442dd800d007a1b14887403d84e20144231801b04d240fc02c90b300621dcc4b04019a16640bc85885c71b750036005801700b20104036827100a201ec02b85bb0ce600f4231826904ea020c92f800d056614a4005805708c600f433982710b760144036807b0082016400b826904ea020c00682b30b1e006c01086ad1b4226d414e8061004e021c31c82df01c2121400c406180c200d47a48f6923c20b240434061993636fc2bb8313207d003601086ad015e497c0338da105b601846d082db003626d435680210242048c3c880a1072e480441a88371c9e) (ReplayFast.packedGroup 6 0xc0400185130892241c27d8161007e01cc3258094800701345bb88f500061f42009c0210016000403482b307aa0de41bd8267048a090c00a818702b6045c0b58111024e083410987690ec6040c00980170996284a00bc3b111ad004e24b845508823b3c04b813d12c9001e05780648007035c282873a8003000c009800700020034021801700da0274373852b28364efc6968e770016235a00bc001008600340038013000601a400286e106ea091425393bf28be04a45f181cb1cee041c024800b04ce11a400b843f011216440a440178252003400286e10086072c3c493bf094e39dc15283fb06ae058c08f82b301c214dc2a680228003054c0018019002e004c000806d00d20424079800b0b76090c600810102b2007c27e850b06ee03e401a8067074a0324013802d0102201421440278a9a39f200fc00100da000c0848019002e34b413e80071b4211a446b816f02650066001800100160084034801300da092c0a9813b04561b9c27e80f11896013401680810272010405584492362020c43e832b0646205c402833b18150006003801300060d5c1ba800b0042099c122824300321b6c36a8017020209f460084690cc2198c16b8157031a061c0c083b10566517400081f3003e14dc2428451004730d45878c77085100660a980030026001c1ba8267004613f42858021004e00ec159801107a201a436f895d0e16168c005829d030e056c00a81110902517406f80190bf6189c44e88a523be2cf441e8197084e3cca013c243048a099c010835702a60634013800103e6050429b8b0f0055009e0a98021074a0acc1ef811700c614dc2a6802a8047090c122802107f6009c159803b007a0002003c003000e003402286e70b72094c0098ae1013a34b400f804300461a1c3648e77025203440348441092e00b4020803100b626f442d82f501b1011600380050006094c00686e10086072c0eb80130252054c2de8267092e058c0ae82b301c1001e22a8013000e000c04e925f008a125c0a98a5102320f440d440458006001c37385b91b42497c04e806d19661a1c02381530566042409980f70192069410984cc800f1154003402b809a013c214400784ce011c2de80210026000c015803b000e00061e88135000100f662181248057099c02385bd00060acc0138017019a32cc0a98180804f0fec5b64013800614440098045004e1b9c00581ef026e161c68885d6804f0dfc00140138bbe000e0a98002801f03bc4db8fa68007000c1ab819516ad000e0138003001e00340098030801f054c0018027015601a41e8802b00b21a0c007803502620584036809b0f2603e421b8360805f0394625400f804e000c05583d1005601a401083a5001e01a401382b30006008402080e513ae2b5c077806d048a090c0ca80151eee3de40b281050096192c2748f6106062af40a38066804f000c1c08267048a090c013800503a62f8c0a9809101fa058a013c00304860914133838100d2009401a815301fa03ec013809102c2144c9ea843d087600a4185859c804f01a4001838104ce09141218025031a02f40138011065a013458793cc804f0f4400093eb0e261f42012c2b302a6057a009c04d0f9a0bd472c4007892e07ca001c069001600841228243000601040128011000e0454006812d014a28540858153025630ec8dd80ef1eee3de47b887111eda110404940078006161c1218245001601a40c992a30026062c332866301ba001c01a815302cd001e009800b048a000c0c9818b2546198c00381850a1a00940088041004201a4159924901ea04bc05f8099016a016a009c0030016064c27e80250022161c125806902a6065403a8013006a09e40d68c35100a0302009c02500420044005815300ea000c2c3810500d2064c22a850d09fa1e5c055804102aa0e9415980f7013215cc0418537090a0c8c0268077009e03bc0098c5d13da28e404788fc804b000c1218245001600840128115001a00740e9812d014a493c50a810b02a604ac063819b18762d248dd402580161a0c0018041004201a405581930892020c195800f89fa1a0c0208449010630d44028ad88007000c0bd8189001a14341338243048a002c010815500d2112422a800f002200940a98143031a044c013867303ee2bc4840818109a20acc29b802f0d9a4fac0748ab3014201ac5ca40278006099c005850d001e00440a9817b0486062422481430226063422a800d048a00840aa8069007a00440a982b3022e0444093820d0ae6121403e8026809f21cc5684027986a063c5928c5b18c231643248c2c801f000c22a8189001a14341b9802102aa003c8e680610c82013417a8428801f099c12182450042002c09a8153031a0f7c017400384ce0dcc121800b0042000c11a801d002247344aa80d3030d000e03c82670486091403480b3009e000c09a800f00be0eb409086ff03a6014a007c18d0359000e013800b001e099c0428002809f01a4059803500f205fc0bb8005022a099c12182450042110424b80ff0e8a083409a804f0152017a027c74504a611040a1811d0906013c09e84b4816701e400282450566054c0b140a982da066419a881110e22c5c0a5407980164b7c1338243048a00840aa806900f211a40598035004a039c3398683033a02fc05492b5087a26bc0b984ab262a08ea0cec0790016))) (q (ReplayFast.packedGroup 5 0x4502400f80022a62003c00116dd00160008a9480072bbc000c00b000e000400185f307f20012003c007000a000c6998014800f001400080030be6001c05c826b011a02b404589a706d203ac0018005000217cc13580ad010e0b3469982b308c2503c42a400780060004002826b015a022c23080e4800b002c00080030be616c400280170006001c08a80a502a6001c00085f304d6010c006800502b6061c10a83b10659001e00080030be616c4002801708c200ba002c0050002000c2f980690b6209ac01a8243000e003c5ab814502ea01c2007c4610325001e0008003000a01a413580cf02aa115c020800702a601a402b81ac800f43942a380db21b1001600080030be600142d88007001e005e55b81710145003e00082b30b6209ac08a80030be602940c1800d000217cc053832c800f0014000826b0566000c0068a151839001615982430002000c2f9826b0b620014003844f004a054c55b81690135001e1598001000617cc13585b1000e06540538038800f05440b880e4800b0acc000800304d61e5c60e400384e600060058001000e34cc0018001000e08dc00e804302fa01a40018005000e0124021800107a6007411b8a43001a004430a836d12321d640718be328be29c40e585c3092e168c29b877706ae0fd400b8f1f0e66220c41f8809001e0bda00bc003000e007408a800116ee1b7405b88d11785001e0058003000e000400ac08d0251001e001834b0001000e00080031a66002c001806d00020154001800707f20002003c00300020234003864f002e00540284017800600043278021011a01a409f8017017228d40a78ee2802f000409f80b10006193c010808d1ada02ac3048b490656196a003c00100aa000400380510006023400ac04d05da09841b48a5c800f000c1598001078e090c1228021011a35b41fa813f021204141718007002e144c00c8015061e0c4422488fa803302ac47a8abe802f11a44c48017002a0c3c188859702dd005e0728b76802b182403d82a3018605e2003c609092e120c05d89970279000e000800300ba004430a83d3046e1a0c1b6800b004207a4121851f1886148408680ed002d000e000806900060dec05f801504ce091400380c50d05001e1bd80bf06da0de4003878f133a1cfc1b089af002f144c3898708800f0dec02680cb05da001a00ac37b06da0f1c1ea864100270bb4026400380d200040058013006a163c07d837906da099c12282430006490404f8201040608140a68191099a00a407685130e2601343e888f51895000e0008069002600d4121824506da0de407d80fd0b1e008400580b10d060134304814f059e) (q (ReplayFast.packedGroup 3 0x1c0268003001200b400282ed027e007c00e8011000100160018009000a001e1b6837b004900160048003000a001c009813f003a0064018400780060134002870b08661e4432793f3005608140fc82ed002e03dc06a810f0d321e644cf8122800b00a40048003009a003427e801b0016004c09f8005005a007401980ef000e008401b8f7908c24012003c009151a222c007400580060024002800706b602ac08d80210bba49dc1e48022805b01540014001800209fa015c00107c100a60008392804f000403f40258002122a011c00109ad00860008af4803f00041de401d80022a2200cc0011525005e000806e802b) (ReplayFast.packedGroup 0 0x12005401380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41234 : (runProg 6 (evenMask 217) (s41234,get4 s41234 0) p41234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s41234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7127,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4788 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1645,(R Z5507 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2717 49),Z6464,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3762,Z7440,(R u100 Z176 100)⟩,⟨Z1048,(R Z4917 u112 112),Z1048,Z1048⟩,⟨(R Z1923 u103 103),(R (R (R Z5818 u42 42) u103 103) u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z3013 u90 90),Z6672,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7662,(R u1 Z424 1)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨Z2249,Z5998,Z2249,Z2249⟩,⟨(R u127 Z3162 127),Z6831,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z604,Z4508,Z7811,Z604⟩,⟨(R Z1443 u90 90),Z5362,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2520 49),Z6244,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3269 63),Z6984,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7170,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R (R Z4810 u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5640 u120 120),Z1712,Z1712⟩,⟨Z2775,Z6514,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7484,(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),Z4955,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5848 u42 42) u106 106) u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3056 127),Z6707,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,(R Z4108 u112 112),Z7686,Z486⟩,⟨(R u26 Z1295 26),Z5136,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2312,Z6042,Z2312,Z2312⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R Z5404 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6284,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7025,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3642,Z7342,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4846 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5692 u42 42) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2847 127),Z6552,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,Z7587,(R Z272 u38 38)⟩,⟨(R u82 Z1120 82),Z5006,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z2105 u42 42),(R (R Z5869 u112 112) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3095,Z6744,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4288 u42 42) u106 106),Z7720,(R u79 Z539 79)⟩,⟨Z1366,(R Z5180 u120 120),Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u42 42),Z6090,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3226,Z6898,Z3226,Z3226⟩⟩,⟨⟨Z688,(R Z4716 u112 112),Z688,Z688⟩,⟨(R u26 Z1518 26),(R Z5440 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2595 49),Z6330,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7067,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,Z7391,(R u65 Z126 65)⟩,⟨(R u84 Z951 84),(R Z4889 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5736 u42 42) u106 106),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2943 113),Z6594,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,Z7639,(R u79 Z340 79)⟩,⟨Z1181,Z5049,Z1181,Z1181⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨Z3118,Z6807,Z3118,Z3118⟩⟩,⟨⟨Z579,Z4368,Z7760,Z579⟩,⟨Z1401,Z5326,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6132,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6959,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z711,(R Z4749 u72 72),Z711,Z711⟩,⟨(R Z1551 u90 90),(R (R Z5485 u103 103) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2669 u20 20),Z6420,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3551,Z7136,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4794 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z5596,Z1655,Z1655⟩,⟨(R u113 Z2731 113),Z6480,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3769,Z7444,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1057,Z4939,Z1057,Z1057⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5824 u103 103) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6680,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u72 72) u120 120),Z7673,(R u65 Z440 65)⟩,⟨Z1274,(R Z5098 u112 112),Z1274,Z1274⟩,⟨(R (R Z2268 u36 36) u42 42),Z6012,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),Z6836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z610,(R (R (R Z4621 u42 42) u103 103) u106 106),Z7843,Z610⟩,⟨Z1468,(R Z5370 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6252,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z6990,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3614,Z7297,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),(R Z4827 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5651 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2779 u38 38),Z6522,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7488,(R u65 Z237 65)⟩,⟨Z1086,(R Z4963 u120 120),Z1086,Z1086⟩,⟨(R u102 Z1970 102),(R (R Z5852 u42 42) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4140,Z7693,(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1304 26),(R Z5144 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2319,Z6056,Z2319,Z2319⟩,⟨Z3210,Z6880,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4668 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5411,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7348,Z88⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4853 u72 72),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5701,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2870,Z6560,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z283 102),Z3868,Z7611,(R u102 Z283 102)⟩,⟨Z1129,Z5011,Z1129,Z1129⟩,⟨Z2122,Z5882,Z2122,Z2122⟩,⟨Z3100,Z6767,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z550 79),(R Z4299 u112 112),Z7726,(R u79 Z550 79)⟩,⟨Z1381,(R Z5188 u112 112),Z1381,Z1381⟩,⟨(R (R Z2374 u38 38) u42 42),Z6098,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z6920,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,Z4732,Z692,Z692⟩,⟨Z1529,(R (R Z5447 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2610 49),Z6340,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7077,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7396,(R u65 Z130 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4894 u72 72) u112 112),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u100 Z1868 100),(R Z5740 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2953 113),Z6610,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z3980 u72 72),Z7643,(R u24 Z356 24)⟩,⟨(R u24 Z1190 24),(R Z5053 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2214,Z5972,Z2214,Z2214⟩,⟨Z3122,Z6818,Z3122,Z3122⟩⟩,⟨⟨Z586,Z4448,Z7764,Z586⟩,⟨(R u26 Z1410 26),(R (R Z5345 u42 42) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2475 u40 40),Z6150,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3257 127),Z6971,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R Z4755 u72 72),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5492 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),Z6436,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,Z7114,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,Z7149,(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R Z4798 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6488,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,Z7451,(R u1 Z201 1)⟩,⟨Z1064,Z4946,Z1064,Z1064⟩,⟨(R u102 Z1958 102),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3024 63),Z6688,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4060,Z7678,(R u65 Z452 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5120 u42 42) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u100 Z2288 100),Z6022,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3188,Z6845,Z3188,Z3188⟩⟩,⟨⟨Z614,(R Z4648 u103 103),Z7848,Z614⟩,⟨Z1478,(R Z5395 u103 103),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6262,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6998,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7330,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R (R Z4834 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5659 u112 112),Z1765,Z1765⟩,⟨(R u102 Z2798 102),Z6530,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z247,Z3842,Z7575,Z247⟩,⟨Z1096,(R (R Z4984 u42 42) u106 106),Z1096,Z1096⟩,⟨(R Z1999 u40 40),(R (R Z5857 u112 112) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3082,Z6727,Z3082,Z3082⟩⟩,⟨⟨Z512,(R Z4176 u112 112),Z7700,Z512⟩,⟨(R u26 Z1311 26),(R (R (R Z5165 u42 42) u103 103) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨Z3216,Z6885,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z658 79),(R Z4680 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5415 u120 120),Z1510,Z1510⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6304,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3355,Z7034,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7352,(R u1 Z92 1)⟩,⟨Z937,(R Z4858 u72 72),Z937,Z937⟩,⟨(R u100 Z1853 100),(R Z5706 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2912,Z6568,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),Z3875,Z7629,(R u102 Z293 102)⟩,⟨Z1167,(R (R Z5037 u42 42) u106 106),Z1167,Z1167⟩,⟨(R Z2131 u106 106),Z5922,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3108,Z6777,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),Z4308,Z7731,(R u79 Z557 79)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨(R u102 Z2394 102),Z6110,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),Z6930,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,(R Z4738 u72 72),Z697,Z697⟩,⟨Z1536,Z5452,Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z6348,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z7424,Z152⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4900 u72 72) u112 112),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1891,Z5746,Z1891,Z1891⟩,⟨Z2961,Z6620,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z370 24),(R Z3991 u72 72),Z7649,(R u24 Z370 24)⟩,⟨(R u24 Z1197 24),Z5075,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6823,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z590,Z4464,Z7768,Z590⟩,⟨Z1427,(R Z5349 u120 120),Z1427,Z1427⟩,⟨(R Z2479 u40 40),Z6160,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3261 127),Z6976,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z721,(R Z4763 u72 72),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5497,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6444,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3505,Z7118,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7165,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4806 u42 42) u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z212 1),Z3800,Z7477,(R u1 Z212 1)⟩,⟨(R Z1074 u81 81),Z4950,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4093 u42 42) u106 106),Z7682,(R u26 Z465 26)⟩,⟨(R u26 Z1289 26),Z5127,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2301,Z6030,Z2301,Z2301⟩,⟨Z3196,Z6861,Z3196,Z3196⟩⟩,⟨⟨Z618,(R (R Z4653 u42 42) u106 106),Z618,Z618⟩,⟨Z1482,(R (R (R Z5399 u42 42) u106 106) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6276,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,Z7007,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7334,(R u65 Z62 65)⟩,⟨(R u79 Z790 79),(R Z4838 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1789 u36 36),(R (R Z5688 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6538,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z268,Z3854,Z7583,Z268⟩,⟨Z1110,(R (R Z4995 u42 42) u106 106),Z1110,Z1110⟩,⟨Z2095,(R (R Z5863 u112 112) u120 120),Z2095,Z2095⟩,⟨Z3091,Z6736,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),Z4256,Z7707,(R u15 Z519 15)⟩,⟨Z1343,(R (R (R Z5174 u42 42) u106 106) u112 112),Z1343,Z1343⟩,⟨Z2351,Z6080,Z2351,Z2351⟩,⟨Z3222,Z6891,Z3222,Z3222⟩⟩,⟨⟨Z671,(R Z4700 u120 120),Z671,Z671⟩,⟨Z1514,Z5432,Z1514,Z1514⟩,⟨(R u113 Z2575 113),Z6312,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,Z7057,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,Z7368,(R u65 Z115 65)⟩,⟨Z943,(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),Z943,Z943⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5732 u42 42) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2929 49),Z6584,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,Z7633,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R Z5041 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z5942,Z2189,Z2189⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩,⟨⟨Z569,Z4348,Z7746,Z569⟩,⟨(R u26 Z1395 26),(R (R Z5320 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6124,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z6936,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,(R Z4745 u72 72),Z705,Z705⟩,⟨Z1546,(R Z5460 u112 112),Z1546,Z1546⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3452,Z7104,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3758,Z7432,(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,Z4905,Z1023,Z1023⟩,⟨(R Z1896 u38 38),(R Z5750 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2980 26),Z6656,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4005 u72 72),Z7656,(R u1 Z414 1)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5085 u120 120),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨(R u127 Z3151 127),Z6827,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z595,Z4492,Z7795,Z595⟩,⟨(R u84 Z1437 84),(R (R Z5356 u42 42) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4767 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1620 24),(R (R Z5503 u112 112) u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2705 49),Z6454,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,Z7123,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7129,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4791 u72 72) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1648,Z5508,Z1648,Z1648⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3763,Z7441,(R u100 (R u84 Z177 84) 100)⟩,⟨Z1051,(R Z4918 u120 120),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6674,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4028 u72 72),Z7663,(R u1 Z426 1)⟩,⟨(R u26 Z1236 26),Z5091,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2252,Z6000,Z2252,Z2252⟩,⟨(R u127 Z3163 127),Z6833,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z605,Z4512,Z7813,Z605⟩,⟨Z1447,(R (R Z5366 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2521 49),Z6246,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3270 63),Z6987,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7171,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4811 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5647 u112 112) u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2776 u38 38),Z6516,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3814,Z7485,(R u65 Z227 65)⟩,⟨(R u24 Z1080 24),(R (R Z4959 u42 42) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1967 102),(R (R (R Z5849 u42 42) u106 106) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3057 127),Z6708,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z496,(R Z4112 u120 120),Z7687,Z496⟩,⟨(R u26 Z1298 26),Z5137,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨Z3203,Z6877,Z3203,Z3203⟩⟩,⟨⟨Z643,(R (R (R Z4663 u42 42) u106 106) u120 120),Z643,Z643⟩,⟨Z1499,Z5406,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6286,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3645,Z7343,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z4847 u72 72),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u100 Z1846 100),(R Z5694 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2850 127),Z6554,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3863,Z7594,(R Z273 u38 38)⟩,⟨(R u82 Z1121 82),(R Z5008 u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2107 u42 42),(R (R Z5870 u112 112) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3096,Z6745,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z543 79),Z4292,Z7723,(R u79 Z543 79)⟩,⟨Z1369,(R Z5184 u120 120),Z1369,Z1369⟩,⟨(R (R Z2370 u38 38) u42 42),Z6092,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3227,Z6899,Z3227,Z3227⟩⟩,⟨⟨Z689,(R Z4720 u112 112),Z689,Z689⟩,⟨(R u26 Z1519 26),Z5441,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2596 49),Z6332,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z7070,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7393,(R u65 Z127 65)⟩,⟨(R u84 Z952 84),(R (R Z4890 u72 72) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2946 113),Z6596,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7640,(R u79 Z343 79)⟩,⟨(R u24 Z1184 24),Z5050,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2204,Z5966,Z2204,Z2204⟩,⟨Z3119,Z6815,Z3119,Z3119⟩⟩,⟨⟨Z580,Z4424,Z7761,Z580⟩,⟨Z1404,Z5340,Z1404,Z1404⟩,⟨Z2466,Z6136,Z2466,Z2466⟩,⟨(R u127 Z3254 127),Z6968,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R Z4750 u72 72),Z714,Z714⟩,⟨(R Z1552 u90 90),(R (R Z5489 u42 42) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6430,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3462,Z7109,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7137,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4795 u72 72) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R Z5601 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2732 113),Z6482,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3773,Z7445,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1058,Z4941,Z1058,Z1058⟩,⟨(R u102 Z1955 102),(R (R Z5828 u103 103) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3018,Z6682,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u72 72),Z7674,(R u65 Z441 65)⟩,⟨Z1277,(R Z5099 u120 120),Z1277,Z1277⟩,⟨(R u100 Z2276 100),Z6016,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3177,Z6837,Z3177,Z3177⟩⟩,⟨⟨Z611,(R (R (R Z4624 u42 42) u103 103) u106 106),Z7844,Z611⟩,⟨Z1469,Z5371,Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6254,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z6991,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7302,Z35⟩,⟨(R u15 Z764 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5652,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z6524,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,Z7567,(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),Z4964,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z1975 102),(R Z5853 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3068,Z6716,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4144,Z7694,(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1307 26),(R Z5145 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2326,Z6060,Z2326,Z2326⟩,⟨Z3212,Z6881,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4669 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1505 26),(R (R Z5412 u112 112) u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2549 49),Z6298,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7031,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,Z7349,(R u1 Z89 1)⟩,⟨Z917,(R (R Z4855 u72 72) u112 112),Z917,Z917⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5702 u112 112) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u24 Z2872 24),Z6562,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z290,Z3869,Z7624,Z290⟩,⟨(R u24 Z1130 24),(R (R (R Z5029 u42 42) u103 103) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2125,Z5890,Z2125,Z2125⟩,⟨Z3101,Z6768,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R Z4300 u112 112),Z7727,(R u79 Z551 79)⟩,⟨Z1382,(R Z5189 u112 112),Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z6100,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z6921,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,(R Z4733 u72 72),Z693,Z693⟩,⟨Z1530,Z5449,Z1530,Z1530⟩,⟨(R u113 Z2621 113),Z6342,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,Z7079,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3725,Z7397,Z139⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4897 u72 72),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z6612,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z3985 u72 72),Z7644,(R u24 Z359 24)⟩,⟨(R u24 Z1191 24),(R Z5054 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z3123,Z6819,Z3123,Z3123⟩⟩,⟨⟨Z587,Z4452,Z7765,Z587⟩,⟨Z1413,Z5346,Z1413,Z1413⟩,⟨(R Z2476 u40 40),Z6152,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3258 127),Z6972,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,(R Z4756 u72 72),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5493 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6438,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3498,Z7115,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7150,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4800 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5632 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,Z7452,(R u1 Z206 1)⟩,⟨(R Z1070 u81 81),Z4947,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1959 102),(R (R Z5841 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3025 63),Z6692,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4072,Z7679,Z455⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5124 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6024,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3191,Z6846,Z3191,Z3191⟩⟩,⟨⟨Z615,(R (R Z4649 u42 42) u106 106),Z7850,Z615⟩,⟨Z1479,(R Z5396 u103 103),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6264,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6999,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7331,(R u1 Z40 1)⟩,⟨(R u15 Z768 15),(R (R Z4835 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1782,(R Z5660 u120 120),Z1782,Z1782⟩,⟨(R u102 Z2799 102),Z6532,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z249,Z3845,Z7576,Z249⟩,⟨(R u82 Z1107 82),Z4986,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2001 u40 40),(R Z5858 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3085,Z6728,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),(R Z4180 u120 120),Z7701,(R u15 Z513 15)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z5166 u103 103),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3218,Z6886,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),(R Z4684 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1511 26),(R Z5416 u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2572 113),Z6306,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7035,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,Z7357,(R u1 Z101 1)⟩,⟨(R Z939 u20 20),(R (R Z4877 u72 72) u103 103),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u100 Z1854 100),Z5707,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2920 49),Z6570,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,Z7630,(R Z294 u72 72)⟩,⟨Z1168,(R (R (R Z5038 u42 42) u106 106) u112 112),Z1168,Z1168⟩,⟨(R Z2133 u106 106),Z5930,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,Z6781,Z3109,Z3109⟩⟩,⟨⟨Z562,Z4312,Z7732,Z562⟩,⟨Z1392,Z5314,Z1392,Z1392⟩,⟨(R (R Z2397 u106 106) u112 112),Z6112,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),Z6931,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z702,(R Z4739 u72 72),Z702,Z702⟩,⟨Z1540,Z5453,Z1540,Z1540⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3745,Z7426,(R Z162 u20 20)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z4901 u72 72) u120 120),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z1892 u38 38),(R (R Z5747 u112 112) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R Z375 u40 40),(R Z3992 u72 72),Z7650,(R Z375 u40 40)⟩,⟨(R u24 Z1198 24),Z5077,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2236,Z5985,Z2236,Z2236⟩,⟨(R u63 Z3138 63),Z6824,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z591,Z4468,Z7787,Z591⟩,⟨(R u84 Z1428 84),Z5350,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2509 49),Z6162,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),Z6977,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z722,(R (R Z4764 u72 72) u112 112),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5499 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6448,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3506,Z7119,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7166,(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4807 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5636 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z6500,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3808,Z7480,(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),Z4951,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5845 u42 42) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3049 127),Z6702,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4096 u42 42) u106 106),Z7683,(R u26 Z471 26)⟩,⟨(R u26 Z1291 26),(R (R Z5131 u42 42) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2302,Z6032,Z2302,Z2302⟩,⟨Z3197,Z6872,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4656 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R (R (R Z5400 u42 42) u106 106) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6278,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7013,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7338,(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R (R Z4842 u42 42) u72 72) u106 106),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u100 Z1799 100),(R (R (R Z5689 u42 42) u106 106) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2815 63),Z6540,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3858,Z7584,(R Z269 u38 38)⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨Z2096,(R Z5864 u112 112),Z2096,Z2096⟩,⟨Z3092,Z6737,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4264,Z7709,(R u15 Z524 15)⟩,⟨Z1362,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1362,Z1362⟩,⟨Z2352,Z6082,Z2352,Z2352⟩,⟨Z3223,Z6892,Z3223,Z3223⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1515,(R (R Z5436 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6314,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3375,Z7060,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,Z7375,(R u65 Z116 65)⟩,⟨(R u84 Z948 84),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1858 100),(R (R Z5733 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2930 49),Z6588,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7634,(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R Z5044 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨Z3113,Z6791,Z3113,Z3113⟩⟩,⟨⟨Z573,(R Z4356 u112 112),Z7754,Z573⟩,⟨(R u26 Z1397 26),(R Z5323 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z6941,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,(R Z4746 u72 72),Z708,Z708⟩,⟨(R Z1547 u90 90),(R Z5461 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2647,Z6410,Z2647,Z2647⟩,⟨Z3454,Z7105,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3759,Z7433,(R (R Z166 u20 20) u36 36)⟩,⟨Z1044,Z4906,Z1044,Z1044⟩,⟨(R u102 Z1905 102),(R Z5751 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2986 u42 42),Z6660,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4007 u72 72),Z7657,(R u1 Z415 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5086,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6828,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z601,Z4496,Z7796,Z601⟩,⟨(R u84 Z1438 84),(R Z5359 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2516 49),Z6234,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),Z6981,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4784 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1621 24),(R Z5504 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2706 49),Z6456,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7134,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R (R Z5591 u42 42) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2724,Z6474,Z2724,Z2724⟩⟩,⟨⟨(R u84 Z181 84),Z3764,Z7442,(R u84 Z181 84)⟩,⟨Z1052,Z4920,Z1052,Z1052⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6676,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4032 u72 72),Z7664,(R u65 Z434 65)⟩,⟨(R u26 Z1238 26),(R (R Z5095 u42 42) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2261,Z6008,Z2261,Z2261⟩,⟨(R u127 Z3164 127),Z6834,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z606,(R (R Z4528 u42 42) u106 106),Z7817,Z606⟩,⟨Z1452,Z5367,Z1452,Z1452⟩,⟨(R u49 Z2522 49),Z6248,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),Z6988,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7172,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z4812 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5648 u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2777 u38 38),Z6518,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7486,(R u65 Z232 65)⟩,⟨Z1084,Z4960,Z1084,Z1084⟩,⟨(R u102 Z1968 102),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3061 127),Z6710,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4116,Z7689,(R Z506 u90 90)⟩,⟨(R u26 Z1300 26),(R (R Z5141 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2314,Z6052,Z2314,Z2314⟩,⟨Z3208,Z6878,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z5408 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6288,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7028,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7344,(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R Z4851 u72 72) u103 103),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u100 Z1847 100),(R Z5695 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6556,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z3864,Z7595,Z281⟩,⟨Z1122,(R Z5009 u120 120),Z1122,Z1122⟩,⟨(R Z2108 u42 42),(R Z5872 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3097,Z6746,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z544 79),Z4296,Z7724,(R u79 Z544 79)⟩,⟨Z1370,Z5186,Z1370,Z1370⟩,⟨(R Z2372 u38 38),Z6094,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3228,Z6900,Z3228,Z3228⟩⟩,⟨⟨Z690,(R Z4724 u120 120),Z690,Z690⟩,⟨Z1520,Z5442,Z1520,Z1520⟩,⟨(R u49 Z2597 49),Z6336,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7394,(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R (R Z4891 u72 72) u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5738,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2947 113),Z6600,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,Z7641,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1185 24),(R (R Z5051 u112 112) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨Z3120,Z6816,Z3120,Z3120⟩⟩,⟨⟨Z581,(R Z4440 u103 103),Z7762,Z581⟩,⟨(R u26 Z1406 26),Z5341,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2467,Z6140,Z2467,Z2467⟩,⟨(R u127 Z3255 127),Z6969,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R Z4752 u72 72),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5490 u42 42) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6432,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7143,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4796 u72 72) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5602,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2733 113),Z6484,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3774,Z7448,Z194⟩,⟨Z1059,(R Z4944 u103 103),Z1059,Z1059⟩,⟨(R u102 Z1956 102),(R (R Z5838 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z3019 63),Z6684,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4048 u72 72),Z7675,(R u65 Z446 65)⟩,⟨Z1280,Z5100,Z1280,Z1280⟩,⟨(R u100 Z2277 100),Z6018,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3182,Z6838,Z3182,Z3182⟩⟩,⟨⟨Z612,(R (R Z4636 u103 103) u112 112),Z7846,Z612⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6256,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z6996,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7305,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4832 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5656 u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2789 102),Z6526,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7573,(R u65 Z239 65)⟩,⟨(R u24 Z1091 24),Z4965,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z1989,(R Z5854 u120 120),Z1989,Z1989⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4164 u42 42) u106 106),Z7695,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5146,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨Z3214,Z6882,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4672 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),(R Z5413 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2568 113),Z6300,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7032,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,Z7350,(R u1 Z90 1)⟩,⟨Z935,(R (R Z4856 u72 72) u120 120),Z935,Z935⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5704 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u24 Z2874 24),Z6564,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3873,Z7626,(R u102 Z291 102)⟩,⟨Z1141,(R (R Z5033 u103 103) u120 120),Z1141,Z1141⟩,⟨Z2128,Z5902,Z2128,Z2128⟩,⟨Z3105,Z6774,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z555 79),(R Z4301 u120 120),Z7728,(R u79 Z555 79)⟩,⟨Z1388,(R Z5190 u120 120),Z1388,Z1388⟩,⟨(R u102 Z2383 102),Z6106,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),Z6927,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4735 u72 72),Z694,Z694⟩,⟨Z1534,(R Z5450 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2624 113),Z6344,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z7080,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z7422,Z141⟩,⟨(R u84 Z1004 84),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,(R Z5743 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,(R Z3987 u72 72),Z7646,Z364⟩,⟨(R u24 Z1192 24),(R Z5055 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2218,Z5980,Z2218,Z2218⟩,⟨Z3124,Z6820,Z3124,Z3124⟩⟩,⟨⟨Z588,(R Z4456 u112 112),Z7766,Z588⟩,⟨(R u84 Z1425 84),Z5347,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2477,Z6156,Z2477,Z2477⟩,⟨(R u127 Z3259 127),Z6973,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R Z4757 u72 72),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),Z6440,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3500,Z7116,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7151,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4801 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5633 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3797,Z7456,(R u1 Z207 1)⟩,⟨(R Z1071 u81 81),(R Z4948 u112 112),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1960 102),(R (R Z5842 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3035 63),Z6696,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,Z4076,Z7680,Z459⟩,⟨(R (R Z1286 u81 81) u90 90),Z5125,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨Z3194,Z6854,Z3194,Z3194⟩⟩,⟨⟨Z616,(R (R Z4651 u42 42) u106 106),Z7851,Z616⟩,⟨Z1480,(R (R Z5397 u42 42) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6272,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7000,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7332,(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4836 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1783,Z5661,Z1783,Z1783⟩,⟨(R Z2801 u120 120),Z6534,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z258,Z3847,Z7577,Z258⟩,⟨(R u82 Z1108 82),(R Z4988 u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2002 u40 40),(R Z5860 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3086,Z6729,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),Z4184,Z7702,(R u15 Z517 15)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5172 u42 42) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨Z3220,Z6889,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1512 26),Z5417,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2573 113),Z6308,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7036,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3683,Z7360,(R u1 Z103 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4883 u42 42) u72 72) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2921 49),Z6572,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,Z7631,(R u15 Z302 15)⟩,⟨Z1171,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1171,Z1171⟩,⟨(R Z2134 u106 106),Z5934,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,Z6782,Z3110,Z3110⟩⟩,⟨⟨Z565,Z4328,Z7737,Z565⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z6934,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R Z4740 u72 72),Z703,Z703⟩,⟨Z1541,(R (R Z5457 u42 42) u106 106),Z1541,Z1541⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,Z7429,(R Z163 u36 36)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z4902 u72 72) u120 120),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z1893 u38 38),(R Z5748 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u26 Z2969 26),Z6628,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z406,(R Z4000 u72 72),Z7651,Z406⟩,⟨(R u24 Z1202 24),(R (R Z5081 u42 42) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z6825,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z593,(R Z4484 u103 103),Z7788,Z593⟩,⟨(R u84 Z1429 84),Z5351,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2510 49),Z6164,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z6978,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,(R (R Z4765 u72 72) u120 120),Z723,Z723⟩,⟨Z1606,(R Z5500 u120 120),Z1606,Z1606⟩,⟨Z2700,Z6450,Z2700,Z2700⟩,⟨Z3517,Z7120,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7168,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4808 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5637 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z6504,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7481,(R u65 Z221 65)⟩,⟨Z1076,Z4953,Z1076,Z1076⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5846 u42 42) u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3050 127),Z6704,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4100,Z7684,(R u26 Z473 26)⟩,⟨(R u26 Z1292 26),(R Z5134 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2303,Z6038,Z2303,Z2303⟩,⟨Z3199,Z6874,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4657 u42 42) u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5401 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6280,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3321,Z7014,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,Z7340,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4843 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1800 100),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2820 63),Z6546,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3859,Z7585,(R Z270 u38 38)⟩,⟨Z1112,(R Z4999 u120 120),Z1112,Z1112⟩,⟨Z2102,(R Z5865 u112 112),Z2102,Z2102⟩,⟨Z3093,Z6739,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),Z4268,Z7718,(R u15 Z525 15)⟩,⟨Z1363,(R (R Z5176 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2358,Z6084,Z2358,Z2358⟩,⟨Z3224,Z6896,Z3224,Z3224⟩⟩,⟨⟨Z684,Z4708,Z684,Z684⟩,⟨Z1516,Z5438,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6320,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3376,Z7063,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,Z7389,(R u65 Z117 65)⟩,⟨(R u84 Z949 84),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u100 Z1859 100),(R (R (R Z5734 u42 42) u106 106) u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2932 49),Z6590,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7637,(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R Z5047 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2192,Z5956,Z2192,Z2192⟩,⟨Z3114,Z6792,Z3114,Z3114⟩⟩,⟨⟨Z574,(R Z4360 u120 120),Z7757,Z574⟩,⟨(R u26 Z1398 26),(R Z5324 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6128,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z6943,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,(R (R Z4747 u72 72) u112 112),Z709,Z709⟩,⟨(R Z1548 u90 90),Z5462,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2652,Z6412,Z2652,Z2652⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3760,Z7434,(R (R Z167 u20 20) u36 36)⟩,⟨Z1045,(R (R Z4914 u42 42) u106 106),Z1045,Z1045⟩,⟨(R u102 Z1906 102),Z5752,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2992,Z6664,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),(R Z4008 u72 72),Z7658,(R u1 Z421 1)⟩,⟨(R u24 (R Z1207 u20 20) 24),Z5087,(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z6829,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z602,(R Z4500 u112 112),Z7809,Z602⟩,⟨Z1439,(R Z5360 u120 120),Z1439,Z1439⟩,⟨(R u49 Z2517 49),Z6236,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),Z6982,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4786 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,(R Z5505 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6458,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7125,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7135,(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R Z4793 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R Z5595 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2727 113),Z6476,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3765,Z7443,(R u100 Z182 100)⟩,⟨Z1053,Z4937,Z1053,Z1053⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6678,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4036 u72 72) u112 112),Z7665,(R u65 Z437 65)⟩,⟨Z1273,Z5097,Z1273,Z1273⟩,⟨(R (R Z2266 u36 36) u42 42),Z6010,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z6835,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z607,(R Z4544 u120 120),Z7842,Z607⟩,⟨Z1466,(R Z5369 u112 112),Z1466,Z1466⟩,⟨(R u49 Z2524 49),Z6250,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z6989,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7296,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4826 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5650 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6520,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,Z7487,(R u65 Z233 65)⟩,⟨Z1085,(R Z4962 u112 112),Z1085,Z1085⟩,⟨(R u102 Z1969 102),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3062 127),Z6712,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4120,Z7692,(R Z507 u106 106)⟩,⟨(R u26 Z1301 26),Z5142,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2315,Z6054,Z2315,Z2315⟩,⟨Z3209,Z6879,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4665 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1501 26),Z5410,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3649,Z7345,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u100 Z1848 100),Z5700,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2860,Z6558,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z282 102),Z3866,Z7596,(R u102 Z282 102)⟩,⟨(R Z1126 u88 88),Z5010,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,Z5878,Z2121,Z2121⟩,⟨Z3099,Z6747,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z545 79),(R Z4297 u112 112),Z7725,(R u79 Z545 79)⟩,⟨Z1371,(R (R Z5187 u112 112) u120 120),Z1371,Z1371⟩,⟨(R (R Z2373 u38 38) u42 42),Z6096,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3229,Z6917,Z3229,Z3229⟩⟩,⟨⟨Z691,(R Z4728 u120 120),Z691,Z691⟩,⟨Z1528,Z5443,Z1528,Z1528⟩,⟨(R u49 Z2598 49),Z6338,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7395,(R u65 Z129 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4892 u72 72),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u100 Z1864 100),(R Z5739 u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2952 113),Z6608,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,(R Z3976 u72 72),Z7642,Z354⟩,⟨(R u24 Z1186 24),(R Z5052 u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨Z3121,Z6817,Z3121,Z3121⟩⟩,⟨⟨Z585,(R (R Z4444 u42 42) u106 106),Z7763,Z585⟩,⟨(R u26 Z1407 26),(R Z5344 u103 103),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2470,Z6148,Z2470,Z2470⟩,⟨(R u127 Z3256 127),Z6970,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,(R Z4753 u72 72),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5491 u42 42) u106 106) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6434,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,Z7113,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7144,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4797 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R Z5605 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6486,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,Z7450,(R u1 Z200 1)⟩,⟨Z1063,(R (R Z4945 u42 42) u106 106),Z1063,Z1063⟩,⟨(R u102 Z1957 102),(R (R (R Z5839 u42 42) u106 106) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3023 63),Z6686,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4052,Z7676,(R u65 Z449 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5101,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2278,Z6020,Z2278,Z2278⟩,⟨Z3185,Z6844,Z3185,Z3185⟩⟩,⟨⟨Z613,(R Z4644 u103 103),Z7847,Z613⟩,⟨Z1471,(R (R Z5393 u103 103) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6260,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z6997,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7320,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4833 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5657,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2796 102),Z6528,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z244,Z3830,Z7574,Z244⟩,⟨(R u24 Z1092 24),Z4980,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z1990,Z5855,Z1990,Z1990⟩,⟨Z3073,Z6720,Z3073,Z3073⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4172,Z7696,(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5147,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨Z3215,Z6883,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),(R Z5414 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2569 113),Z6302,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z7033,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,Z7351,(R u1 Z91 1)⟩,⟨Z936,(R Z4857 u72 72),Z936,Z936⟩,⟨(R u100 Z1852 100),(R Z5705 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2880 u40 40),Z6566,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3874,Z7628,(R u102 Z292 102)⟩,⟨Z1155,(R (R Z5036 u42 42) u106 106),Z1155,Z1155⟩,⟨(R Z2130 u106 106),Z5918,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3107,Z6776,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z556 79),(R Z4304 u120 120),Z7730,(R u79 Z556 79)⟩,⟨Z1389,(R Z5191 u120 120),Z1389,Z1389⟩,⟨Z2384,Z6108,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4736 u72 72),Z695,Z695⟩,⟨Z1535,(R Z5451 u120 120),Z1535,Z1535⟩,⟨(R u113 Z2632 113),Z6346,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z7081,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3733,Z7423,Z146⟩,⟨(R u84 Z1006 84),(R (R Z4899 u72 72) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1886,(R Z5744 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2958 113),Z6618,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z3988 u72 72),Z7647,(R u24 Z365 24)⟩,⟨(R u24 Z1196 24),Z5056,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2225,Z5982,Z2225,Z2225⟩,⟨(R u63 Z3127 63),Z6821,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z589,(R Z4460 u120 120),Z7767,Z589⟩,⟨Z1426,(R Z5348 u112 112),Z1426,Z1426⟩,⟨(R Z2478 u40 40),Z6158,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),Z6974,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R (R (R Z4761 u42 42) u72 72) u106 106),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5496 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2688 84),Z6442,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7164,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4802 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5634 u42 42) u106 106) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6494,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,Z7466,(R u1 Z211 1)⟩,⟨(R Z1072 u81 81),(R Z4949 u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3037 63),Z6698,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4092 u103 103),Z7681,(R u26 Z462 26)⟩,⟨(R Z1287 u81 81),Z5126,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,Z6028,Z2300,Z2300⟩,⟨Z3195,Z6860,Z3195,Z3195⟩⟩,⟨⟨Z617,(R (R Z4652 u42 42) u106 106),Z7852,Z617⟩,⟨Z1481,(R (R Z5398 u42 42) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6274,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7006,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7333,(R u1 Z44 1)⟩,⟨(R u79 Z787 79),(R Z4837 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),Z5662,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z6536,Z2806,Z2806⟩⟩,⟨⟨Z261,Z3848,Z7578,Z261⟩,⟨(R u82 Z1109 82),Z4989,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2083,(R Z5861 u120 120),Z2083,Z2083⟩,⟨Z3087,Z6730,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),Z4188,Z7703,(R u15 Z518 15)⟩,⟨Z1341,(R (R Z5173 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2348,Z6072,Z2348,Z2348⟩,⟨Z3221,Z6890,Z3221,Z3221⟩⟩,⟨⟨Z669,(R Z4696 u112 112),Z669,Z669⟩,⟨(R u26 Z1513 26),Z5431,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6310,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7365,(R u1 Z104 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5726 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2926 49),Z6580,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7632,(R u15 Z308 15)⟩,⟨Z1174,(R (R Z5040 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2135,Z5938,Z2135,Z2135⟩,⟨Z3111,Z6788,Z3111,Z3111⟩⟩,⟨⟨Z567,(R (R Z4344 u42 42) u106 106),Z7743,Z567⟩,⟨Z1394,Z5316,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6122,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z6935,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R (R (R Z4744 u42 42) u72 72) u106 106),Z704,Z704⟩,⟨Z1542,Z5458,Z1542,Z1542⟩,⟨(R u113 Z2636 113),Z6406,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7103,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3756,Z7431,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4903 u72 72),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R Z1894 u38 38),(R Z5749 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2978 26),Z6654,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4004 u72 72),Z7655,(R u1 Z411 1)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5084 u112 112),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨Z3149,Z6826,Z3149,Z3149⟩⟩,⟨⟨Z594,(R (R Z4488 u42 42) u106 106),Z7789,Z594⟩,⟨Z1430,Z5352,Z1430,Z1430⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6979,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4766 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1617 24),Z5502,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2701 49),Z6452,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3519,Z7122,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7169,(R u65 Z25 65)⟩,⟨Z758,(R (R Z4809 u72 72) u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5639 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z6512,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,Z7482,(R u65 Z225 65)⟩,⟨(R u24 Z1078 24),Z4954,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3051 127),Z6706,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4104,Z7685,(R Z481 u42 42)⟩,⟨(R u26 Z1294 26),(R Z5135 u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨Z3200,Z6875,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4660 u42 42) u106 106) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1496,(R (R Z5402 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2541,Z6282,Z2541,Z2541⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7341,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4845 u72 72) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5691 u42 42) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3860,Z7586,(R Z271 u38 38)⟩,⟨(R u82 Z1119 82),(R (R Z5005 u42 42) u106 106),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2104 u42 42),(R Z5867 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,Z6740,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),(R Z4284 u103 103),Z7719,(R u15 Z531 15)⟩,⟨Z1364,(R (R Z5177 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2364,Z6088,Z2364,Z2364⟩,⟨Z3225,Z6897,Z3225,Z3225⟩⟩,⟨⟨Z686,(R (R Z4712 u112 112) u120 120),Z686,Z686⟩,⟨(R u26 Z1517 26),(R Z5439 u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨Z3378,Z7066,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7390,(R u65 Z118 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1860 100),(R (R (R Z5735 u42 42) u106 106) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2940 113),Z6592,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7638,(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z5048 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,Z5958,Z2193,Z2193⟩,⟨Z3116,Z6806,Z3116,Z3116⟩⟩,⟨⟨Z576,Z4364,Z7759,Z576⟩,⟨Z1400,Z5325,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6944,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R (R Z4748 u72 72) u120 120),Z710,Z710⟩,⟨(R Z1549 u90 90),Z5463,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2668 u36 36),Z6416,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3761,Z7439,(R u84 Z175 84)⟩,⟨Z1046,Z4916,Z1046,Z1046⟩,⟨(R u102 Z1907 102),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3002,Z6668,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4020 u72 72) u103 103),Z7659,(R u1 Z423 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5089,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2248,Z5996,Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z6830,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z603,(R Z4504 u120 120),Z7810,Z603⟩,⟨(R u84 Z1440 84),Z5361,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2518 49),Z6242,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6983,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4787 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1644,(R Z5506 u120 120),Z1644,Z1644⟩,⟨(R u49 Z2712 49),Z6460,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,Z7126,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41234 ok41234)
