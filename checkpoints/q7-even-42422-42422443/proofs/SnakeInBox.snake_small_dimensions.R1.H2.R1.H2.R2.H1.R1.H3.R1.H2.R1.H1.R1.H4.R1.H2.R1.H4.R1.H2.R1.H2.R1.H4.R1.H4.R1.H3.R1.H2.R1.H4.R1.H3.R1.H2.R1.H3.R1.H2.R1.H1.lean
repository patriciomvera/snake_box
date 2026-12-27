import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s37920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 828760191729549324) (lf 57349)) (node (lf 127005875364007) (lf 15033172035) (lf 990889781804892210) (lf 127005875364007)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 1004411579695415334) (lf 2105585) (lf 2105585))) (node (node (lf 9740205138888510980100) (lf 3178845) (lf 990889780730806292) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 9298023783451228373008) (lf 1098989367538155594) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 8265069196502723313736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 1098986074036666436) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 3506559) (lf 97862440861732) (lf 12013756563)) (node (lf 16711622837) (lf 9298059818845317169180) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450662432) (lf 107764958093380) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056891) (lf 74768132964360) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 12080021539) (lf 8117396146029278461990) (lf 778273)) (node (lf 15369543813) (lf 1008923970718318632) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 14965620756) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 801715507710803976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3473729) (lf 107758045659148) (lf 1204359)) (node (lf 57728185999369) (lf 1117010368419266646) (lf 9002902921859335503928) (lf 57728185999369)) (node (lf 16175079631) (lf 131953610063926) (lf 16175079631) (lf 16175079631)) (node (lf 16846315731) (lf 122608700391466) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 3260771) (lf 1044942872669356052) (lf 5033517067)) (node (lf 11363716797751741530132) (lf 8265105194513416765456) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825608357357961242) (lf 117661569302606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 1098987168514957382) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237139) (lf 1008895936393117712) (lf 107758045659172) (lf 1237139)) (node (lf 1532085) (lf 9298275991627431346204) (lf 1532085) (lf 1532085)) (node (lf 1876163) (lf 105012487979016) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 828737101985120264) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 864791188510081078) (lf 1044926380263669798) (lf 1826971)) (node (lf 127008023060679) (lf 100067235512366) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 6376062996) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178773) (lf 891787498916200456) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 115454224138260) (lf 4630618117)) (node (lf 61026049810447) (lf 85771570872336) (lf 9003002001051137835064) (lf 61026049810447)) (node (lf 63228026183699) (lf 131953878499386) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 1098976173398417458) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723143) (lf 3441009) (lf 1044956066809085972) (lf 5301723143)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675))) (node (node (lf 12349341832) (lf 1008895937198424092) (lf 1098989367538040868) (lf 12349341832)) (node (lf 516143) (lf 1008906378532012072) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 12818087948) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 945830694041714696) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319057) (lf 13087752250) (lf 945863679390810154) (lf 1319057)) (node (lf 57729259970569) (lf 6863008549512073887796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399517284) (lf 122607492284452) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522847) (lf 9003056017858387312648) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 91266713174036) (lf 79187223900077411688054791)) (node (lf 131954281660560) (lf 95667175669776) (lf 107759388000324) (lf 131954281660560)) (node (lf 14765670596) (lf 9150512907644345892928) (lf 14765670596) (lf 14765670596)) (node (lf 8121147507) (lf 909834883244310596) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 3506553) (lf 1098969576328445988) (lf 1224996691971784712)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 134148203995224) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 119852807774248) (lf 1044926379994726438) (lf 14698111115)) (node (lf 565315) (lf 927851479636181032) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 12818513932) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 9002758780282980319240) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10773348921001831055364) (lf 1116998271643877440) (lf 8560172053591711318066) (lf 10773348921001831055364)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 12818677796) (lf 16040911023) (lf 16040911023)) (node (lf 3244331) (lf 101158828146700) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3506487) (lf 1098976173398310924) (lf 90119)) (node (lf 1035923583015338118) (lf 16643981347) (lf 1098976173398786098) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 105565330604086) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 122606687289382) (lf 7852679251) (lf 7852679251))) (node (node (lf 9740205152083120300036) (lf 3342685) (lf 882806686598234132) (lf 9740205152083120300036)) (node (lf 1482805) (lf 9150485859658302554128) (lf 1099005860212703320) (lf 1482805)) (node (lf 66526963769431) (lf 8855401035659521736776) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393833) (lf 1004413780866187334) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004465171) (lf 100066497421366) (lf 1098976173398310948) (lf 29139004465171)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 105012487421960) (lf 843877) (lf 843877)) (node (lf 1056831) (lf 828737101985054728) (lf 1056831) (lf 1056831))) (node (node (lf 188431) (lf 963869287243235380) (lf 7305793449980110340134) (lf 188431)) (node (lf 56630151028807) (lf 1080987063388209192) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751488355205487820840) (lf 101161445556244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178765) (lf 828737104132898824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1044943972181000204) (lf 1335435)) (node (lf 10920940896786378440712) (lf 1008926176385433690) (lf 909828287046959160) (lf 10920940896786378440712)) (node (lf 16174882961) (lf 9298167919530025418806) (lf 16174882961) (lf 16174882961)) (node (lf 2007157) (lf 120952655151146) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 3211625) (lf 108857557303316) (lf 15944059559947)) (node (lf 16443154611) (lf 9150566924451595370512) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439131) (lf 136353267253326) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 122609103208522) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 107212853018652) (lf 1098986069003108388) (lf 12282159251)) (node (lf 1581237) (lf 819754091852234792) (lf 1581237) (lf 1581237)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 74772696432648) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 927841589735833654) (lf 1044932977064558634) (lf 1564815)) (node (lf 8486430125394151096454) (lf 109962840309806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 127556167467028) (lf 8255283307) (lf 8255283307)) (node (lf 3293461) (lf 9002902895471056437256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 7248052244) (lf 13221568645)) (node (lf 16040452263) (lf 783705503087001616) (lf 7453376426261984362564) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 7896107289032050409536) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664576181) (lf 1004410481391730744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745239183) (lf 3539313) (lf 134148204101652) (lf 11745239183)) (node (lf 135802102669479) (lf 981870486713860124) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 138555109113976) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 115455969452114) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 120952453791780) (lf 6107144219)) (node (lf 1564847) (lf 900822184887795752) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 122606686879756) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 74774038741000) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 1080971125435793466) (lf 127550328864810) (lf 15101075617)) (node (lf 12101532535098123517960) (lf 7084387492795500675124) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584211047) (lf 122608700391460) (lf 7584211047) (lf 7584211047)) (node (lf 3260709) (lf 97859890479116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3178841) (lf 107756703268884) (lf 13355786375)) (node (lf 63225610018867) (lf 8043591143241168617488) (lf 9003056050843736145988) (lf 63225610018867)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 1004418178778546244) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187977) (lf 3375485) (lf 108856349114404) (lf 1187977)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 1044957723861254236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 138546787147816) (lf 7305712385186817523750) (lf 15944730714125)) (node (lf 1614019) (lf 1117002666804314152) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 122610311200780) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 909801896485928968) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 963880277192015907) (lf 8560181060790966075442) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 119858847760436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 134148203995172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359023) (lf 5905874956) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 945857082320945164) (lf 548883)) (node (lf 22542605918217) (lf 16913031292) (lf 882806687940509752) (lf 22542605918217)) (node (lf 16040714439) (lf 9150449851752004452406) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 105014501408806) (lf 8255332435) (lf 8255332435))) (node (node (lf 13490004101) (lf 3440993) (lf 101160975794196) (lf 13490004101)) (node (lf 29140480991253) (lf 123154966773776) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346977352) (lf 8855419050058031251528) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 66528305946681) (lf 122608834773062) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243022085866012676) (lf 107212047712272) (lf 945857082320945188) (lf 1243022085866012676)) (node (lf 11585104751532957843482) (lf 8855364982673246896156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942183) (lf 122604673597448) (lf 942183) (lf 942183)) (node (lf 1007679) (lf 990866690986311688) (lf 1007679) (lf 1007679))) (node (node (lf 1319067) (lf 1008905283517022260) (lf 9002893904764476096550) (lf 1319067)) (node (lf 56630151012359) (lf 1135039055815114792) (lf 56630151012359) (lf 56630151012359)) (node (lf 136904835915977) (lf 122608700391444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1099005860212703244) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 1117015863829921888) (lf 945857084065988664) (lf 10994520702000933650442)) (node (lf 131955221397648) (lf 8855301948771138011194) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867109) (lf 1004410480989077554) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 945866977925742612) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 9298167898639304491024) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 131955757547606) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 1044957722653294666) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 990900775847247908) (lf 14429905047)) (node (lf 1482909) (lf 1008905279020367912) (lf 1482909) (lf 1482909)) (node (lf 1990819) (lf 74774039224328) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 1098953083653881864) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 1008906383028650038) (lf 945857082320945194) (lf 4362346525)) (node (lf 48933166964805) (lf 9150485876150976970798) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 14966161428) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 8560235080896750436360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 828753594659684372) (lf 1543577607)) (node (lf 1433745) (lf 900799095143464976) (lf 7748542345840383574084) (lf 1433745)) (node (lf 16309248211) (lf 113262583201856) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 105015709204536) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222791) (lf 3309941) (lf 882796790993436708) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1134992876326158364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 9150548944137946316878) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 120952655151192) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 107215269134376) (lf 1044956066809085988) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 927847081589604392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134155989721284) (lf 107764957872140) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249050865) (lf 6789149491433807593480) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 12886237248) (lf 7748461271151486107698) (lf 352291)) (node (lf 15638012103) (lf 7600923348458071916596) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 115455096930340) (lf 7449731119) (lf 7449731119)) (node (lf 3211559) (lf 115454224007180) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 127550328487956) (lf 13355901063)) (node (lf 63225878470707) (lf 8043600150440423374864) (lf 990900775847395398) (lf 63225878470707)) (node (lf 48934106488855) (lf 117661166649416) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 990899676537126980) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 3473789) (lf 127550328487972) (lf 1812111379)) (node (lf 94300641436780481776877608) (lf 8265006121918684200988) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827035) (lf 9150666047623862812768) (lf 1827035) (lf 1827035)) (node (lf 14020088513050675347548) (lf 127556167499880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164982626875818004) (lf 927848737299611694) (lf 8560090982201348735014) (lf 10478164982626875818004)) (node (lf 1613893) (lf 14630469672) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 134153237331980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 74774038790152) (lf 3285391) (lf 3285391))) (node (node (lf 56627600613383) (lf 13825761358) (lf 9002920932959310135346) (lf 56627600613383)) (node (lf 120410416439435) (lf 138550545711156) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 860285396503117862) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506479) (lf 134148203511820) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 101162317971468) (lf 1204357)) (node (lf 57727112241161) (lf 981902379597906006) (lf 9002893914660080746552) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 8265042165009354391606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1099000915765919782) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 3539297) (lf 1098979471933243412) (lf 2885787659)) (node (lf 64325255864357) (lf 7896134284241535614992) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 9150593976835685220424) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 1044943972181205062) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 10939924496) (lf 101162317971492) (lf 3691175955)) (node (lf 138001260109979) (lf 9150566931048665137180) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 891787499385962504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 74769206771720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 1135006073083625524) (lf 8560235097389424853030) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 7084360467899201519662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 122609103093780) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440913) (lf 882780301003620360) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 101158828146708) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1135039060579942512) (lf 101162318233656) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 122607492595762) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154255887) (lf 3342701) (lf 120952453791764) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 783712100156768284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 131956025983066) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 115461539430482) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10738647176) (lf 13087506460) (lf 945866977925742628) (lf 10738647176)) (node (lf 1564735) (lf 864791188308672552) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1099000913752653832) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 828737101985251336) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 1135007172595253302) (lf 101162317971498) (lf 6510092321)) (node (lf 48933166964745) (lf 131953073193006) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930661) (lf 122606686879780) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359007) (lf 74774039166984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 945847186716147732) (lf 4764852231)) (node (lf 1581201) (lf 981863889644093456) (lf 8560235113882099269700) (lf 1581201)) (node (lf 16443482323) (lf 131954281152576) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 1098979471933562936) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 3408249) (lf 91265370996772) (lf 1187857)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 8265123247394833252438) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 127558314950744) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1597480) (lf 134148204101668) (lf 14698127515)) (node (lf 17248559289) (lf 1080969471201902632) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 122608834625548) (lf 7449927719) (lf 7449927719)) (node (lf 17249018049) (lf 747672310840082440) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139809902597) (lf 963875884313002048) (lf 9002839868166017318962) (lf 29139809902597)) (node (lf 13490495625) (lf 8855301945472603127860) (lf 13490495625) (lf 13490495625)) (node (lf 16175194287) (lf 14965997604) (lf 16175194287) (lf 16175194287)) (node (lf 3457321) (lf 134148203380748) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541129293831) (lf 3440987) (lf 891810587452260372) (lf 22541129293831)) (node (lf 92487031319406406267060242) (lf 7896071233846752313360) (lf 8560280150977884684358) (lf 92487031319406406267060242)) (node (lf 103367511432038389123694614) (lf 136352864600136) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 1044957722250641476) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 3383707) (lf 882803388063301668) (lf 5570256915)) (node (lf 136902151184567) (lf 8043681221830785957916) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695256) (lf 14965792788) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050869) (lf 1099005860212703327) (lf 17249050869) (lf 17249050869))) (node (node (lf 120957017759898) (lf 864790088797028387) (lf 7305739406784581795878) (lf 120957017759898)) (node (lf 11953940559313576148996) (lf 16912449576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 14965571604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 7748434226463977652232) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 14630469699) (lf 1044932977064869938) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 8265105214304626065460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 1004403883113906214) (lf 1974511) (lf 1974511)) (node (lf 3309875) (lf 990883183660941324) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 882803388063301644) (lf 90117)) (node (lf 127005338427527) (lf 15033983072) (lf 9003001997752602951730) (lf 127005338427527)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 79791760605864921497911300) (lf 3244381) (lf 1044932977064558612) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 109960827043856) (lf 1044950569250914386) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 9150512912042392404040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 1098986069003329604) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 3539327) (lf 990889780730806308) (lf 14161240211)) (node (lf 16711688377) (lf 113260167282716) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 12818571352) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 74769206706184) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 12080930868) (lf 8560118003799113007142) (lf 221207)) (node (lf 1026930679425286276) (lf 1117010363385823272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 97862910623764) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211529) (lf 9002812823478508863496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3506497) (lf 1044942872669356044) (lf 1335431)) (node (lf 10920724715757726105608) (lf 1135024764781297750) (lf 7748542339243313807416) (lf 10920724715757726105608)) (node (lf 15101190289) (lf 136351656640566) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 122608834625578) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 3309923) (lf 107759387836436) (lf 13624270987)) (node (lf 11363716797751741415444) (lf 8855401004873196158992) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825608357357895706) (lf 119860592590926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 1099000917913403462) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237127) (lf 1008913528579162128) (lf 990899676335603748) (lf 1237127)) (node (lf 1532061) (lf 864786790262095912) (lf 1532061) (lf 1532061)) (node (lf 1876131) (lf 74773166751752) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 882780298318872584) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 900819991971561526) (lf 9003056034351061729318) (lf 1237135)) (node (lf 127008023109831) (lf 102266258800686) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449416) (lf 14965997588) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195157) (lf 8117459179931387346952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 5905874964) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 8264843985735028801552) (lf 1044936275868319800) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 8265123232001670463546) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 3457393) (lf 120953527566356) (lf 5301985295)) (node (lf 101717107957911) (lf 10469310492) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 138553498501216) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332443) (lf 1044950575089516626) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 115454627168292) (lf 1269787)) (node (lf 1581247) (lf 1116992771199516712) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 6375637004) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 74772696563720) (lf 8658034801) (lf 8658034801))) (node (node (lf 1581217) (lf 963877535123947578) (lf 107758045659178) (lf 1581217)) (node (lf 57730333745161) (lf 7084369478396991160372) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639378441600868452) (lf 101159298072612) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178789) (lf 1098953083654602760) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 1098969576328445972) (lf 9597689991)) (node (lf 1466419) (lf 9297942718657935556624) (lf 1098986069003272260) (lf 1466419)) (node (lf 16376365266) (lf 8265105220901695832128) (lf 16376365266) (lf 16376365266)) (node (lf 8121147495) (lf 1004413780731969604) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971768328) (lf 3539321) (lf 97859890659364) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 7379517370382741323804) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 9150666042126304673878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019293) (lf 134155384815704) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 123156241842216) (lf 1098969576328478758) (lf 14698373275)) (node (lf 581699) (lf 963880277192015912) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 6376062988) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 801715503818424328) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 882803390747803698) (lf 88255274414891845003001860)) (node (lf 58829979639883) (lf 8855337974269622157364) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 7248535588) (lf 16040714415) (lf 16040714415)) (node (lf 3260715) (lf 107756703219724) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 882806686598234124) (lf 155655)) (node (lf 1035927981061849222) (lf 16644333688) (lf 7305793459875714990136) (lf 1035927981061849222)) (node (lf 13893198023) (lf 7600923349557583544374) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 1004423674323501094) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907719) (lf 3318163) (lf 891813885987192852) (lf 9731907719)) (node (lf 31339638579237) (lf 113259361976336) (lf 134148204101720) (lf 31339638579237)) (node (lf 66526426882121) (lf 9150548940839411433544) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295513) (lf 945864779774967878) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 1335363) (lf 882806686598234148) (lf 10182836931262867980292)) (node (lf 67623924949035) (lf 131951865233436) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 74773166194696) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 882780298318807048) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 963877534721294388) (lf 882796792335859750) (lf 778263)) (node (lf 43435608825863) (lf 1117015860944044072) (lf 43435608825863) (lf 43435608825863)) (node (lf 108807456308923179341512744) (lf 122607894986772) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3195205) (lf 127550328864780) (lf 1597579)) (node (lf 10920940896786378424328) (lf 1135026965952036954) (lf 9002920936257845018680) (lf 10920940896786378424328)) (node (lf 16175079569) (lf 7379562422871689527354) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867123) (lf 122610311200810) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 3260777) (lf 990900775847247892) (lf 15944059559941)) (node (lf 16443187381) (lf 9298140877041540218896) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 138552290541646) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 990902975072010314) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 810737553593761820) (lf 909835981346619428) (lf 14429642899)) (node (lf 1581213) (lf 864790088797028392) (lf 1581213) (lf 1581213)) (node (lf 1892515) (lf 1044940126038065160) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 990866690986377224) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 1098976173398310954) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 7600959373956556062766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 127550328922132) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 8560199052099731406856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13154451589) (lf 3260747) (lf 134148203511828) (lf 13154451589)) (node (lf 16040452239) (lf 819734300642836496) (lf 891820484265033796) (lf 16040452239)) (node (lf 14698602707) (lf 8043681241621995257920) (lf 14698602707) (lf 14698602707)) (node (lf 16443662517) (lf 1004411580903374904) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 3178869) (lf 91262283989028) (lf 13892722831)) (node (lf 100617327796375) (lf 1008892084880736284) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 8043744299713359953998) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599027) (lf 1098993770618060882) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 98959536488483) (lf 127550328864804) (lf 3959644179)) (node (lf 1581121) (lf 12482723880) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 105015306240012) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 1098953083654012936) (lf 8657969217) (lf 8657969217))) (node (node (lf 1335331) (lf 1116994973108994106) (lf 134148203937834) (lf 1335331)) (node (lf 13490512069) (lf 102266661453876) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 108864469516324) (lf 7584211023) (lf 7584211023)) (node (lf 3309861) (lf 101158828015628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 108856349114388) (lf 11208351879)) (node (lf 32439150206995) (lf 7084369458605781860368) (lf 1098986069003436100) (lf 32439150206995)) (node (lf 48934106587207) (lf 9150666030031676768320) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 107758045659199) (lf 7986896951) (lf 7986896951))) (node (node (lf 1319057) (lf 3391869) (lf 111055640805412) (lf 1319057)) (node (lf 66524279119913) (lf 7379535384781250838556) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 9150666044325327929434) (lf 778327) (lf 778327)) (node (lf 14020102025499227619436) (lf 120953527591004) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129237069845) (lf 138551552344104) (lf 7748434242956652068902) (lf 51129237069845)) (node (lf 1630403) (lf 1135017065582231592) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 127550328922124) (lf 16577781959) (lf 16577781959)) (node (lf 3227907) (lf 74772696612872) (lf 3227907) (lf 3227907))) (node (node (lf 56628003282983) (lf 963880282359513160) (lf 9002902918560800620594) (lf 56628003282983)) (node (lf 12175328513094792527882) (lf 123157382692916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 134155384815652) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408175) (lf 120952453365772) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 101160975794188) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 8117450199120411656248) (lf 57727112241189)) (node (lf 13893165199) (lf 9298023804341949300790) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 122606687453222) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490069641) (lf 3473761) (lf 990893079265738772) (lf 13490069641)) (node (lf 64324987412517) (lf 131951059927056) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549304248486510664) (lf 9150566955237920948296) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926621024345) (lf 990900776048754758) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182836931262867980292) (lf 810737552788455440) (lf 101160975794212) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 8265105201110486532124) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 1004393985495842824) (lf 942187) (lf 942187)) (node (lf 974959) (lf 1044909887320064008) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 1008913530995081268) (lf 7748524314949199642662) (lf 1319063)) (node (lf 56630687883271) (lf 1135043453861691432) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 108858027065364) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3342661) (lf 91262015537172) (lf 1089541)) (node (lf 10994736881380318601250) (lf 1135030262339436640) (lf 9002956965054864048184) (lf 10994736881380318601250)) (node (lf 131956429406352) (lf 9298023806540972556346) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867061) (lf 1004411580500721714) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 3244397) (lf 111056580591636) (lf 1171471)) (node (lf 30239992635415) (lf 9150666003643397701648) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 136353804124246) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 111057922941002) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376969) (lf 864780749122306076) (lf 1044943972181000228) (lf 12416376969)) (node (lf 2072757) (lf 1080962874132037672) (lf 2072757) (lf 2072757)) (node (lf 8929278100447367282850) (lf 1098953083654234120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 747672307484622856) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 101160975794218) (lf 6509830173)) (node (lf 57729259987013) (lf 113261375242286) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 134153237331988) (lf 16846250187) (lf 16846250187)) (node (lf 3473693) (lf 9002956938666584981512) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 882796790993436692) (lf 2617319431)) (node (lf 1974447) (lf 9664004112) (lf 909834882774548548) (lf 1974447)) (node (lf 14698569875) (lf 117660629778496) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 122607895248952) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706439) (lf 3342709) (lf 891803990382395428) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 8265123242996786741326) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 122610311200856) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 109962102112296) (lf 120953527566372) (lf 10537361555)) (node (lf 1441222253865320480) (lf 963875879145439272) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 107758515421196) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 7231871349203642138632) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 12885450816) (lf 828760193877082162) (lf 417827)) (node (lf 13490512009) (lf 7896071253637961613364) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 122609640030244) (lf 16175194347) (lf 16175194347)) (node (lf 3326247) (lf 5905743884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 134148203560980) (lf 13356032135)) (node (lf 63225878437907) (lf 9150404794865009737744) (lf 1044943972181147718) (lf 63225878437907)) (node (lf 65426915254295) (lf 119860189937736) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130803) (lf 1004423676336767044) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 3506557) (lf 7248101412) (lf 3422724115)) (node (lf 12416639157) (lf 109961632350236) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 9298240000213807661152) (lf 1827031) (lf 1827031)) (node (lf 14020102025498824900700) (lf 127550597431391) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875817996) (lf 1008913530592428078) (lf 801732000385220646) (lf 10478164982626875817996)) (node (lf 1459221259681833026) (lf 15033172008) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1908841) (lf 134148203995148) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 1098953083654062088) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 13826023502) (lf 945853784188928050) (lf 30239724199943)) (node (lf 129206509461643) (lf 7896134304032744914996) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200706664) (lf 801731999512805414) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522863) (lf 801731996492808204) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1098979471933243404) (lf 1335429)) (node (lf 31338833158153) (lf 1008923975214694486) (lf 7453376419664914595896) (lf 31338833158153)) (node (lf 15101190345) (lf 9150485880549023481910) (lf 15101190345) (lf 15101190345)) (node (lf 16443662515) (lf 101159298072618) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 3162467) (lf 891820483057057812) (lf 5033271307)) (node (lf 64325255864341) (lf 8043708236831480463376) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 9298167929425630068808) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1044957722384859206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838659591) (lf 13087408144) (lf 1098979471933243428) (lf 5838659591)) (node (lf 1126004372998078618) (lf 9150593952646429409308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 747672307484491784) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 1135014320561684532) (lf 1044926379995103270) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 98967723868206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 115455096930324) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 9002893888271801679880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 107756703219732) (lf 4630585349)) (node (lf 1433647) (lf 1135043456478969976) (lf 1098979471933505592) (lf 1433647)) (node (lf 63228026216531) (lf 113262180548666) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 1004423675128807474) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 3285391) (lf 127550328864788) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 810733698323644444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 136354072559706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 115455096979538) (lf 2056315) (lf 2056315))) (node (node (lf 12349341846) (lf 963877533110681628) (lf 111056580591652) (lf 12349341846)) (node (lf 532543) (lf 900819985864507432) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 12817956876) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 882780298319003656) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319069) (lf 1135014320695902262) (lf 1098979471933243434) (lf 1319069)) (node (lf 57729259986953) (lf 136351119769646) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 12818137124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408159) (lf 1098953083654438920) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 91265370996756) (lf 2617434119)) (node (lf 1974465) (lf 1008885487810969616) (lf 9002956971651933814852) (lf 1974465)) (node (lf 16443400389) (lf 136352327729216) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 1099000916973879352) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 3424633) (lf 990883183660941348) (lf 9346855575561)) (node (lf 35737953558581) (lf 7379508363183486566428) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 9150566962934502342742) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 12818677848) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 113262784528424) (lf 801731996492840998) (lf 12550627475)) (node (lf 2105537) (lf 1116998268757737512) (lf 2105537) (lf 2105537)) (node (lf 7986798631) (lf 111057050353676) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 8117315064743311228936) (lf 17248952545) (lf 17248952545))) (node (node (lf 55528894308389) (lf 981890282822516800) (lf 7305793456577180106802) (lf 55528894308389)) (node (lf 128106595131529) (lf 109963242962996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943823) (lf 120952655151140) (lf 16040943823) (lf 16040943823)) (node (lf 3506473) (lf 91262015537164) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541129293829) (lf 3473755) (lf 909824986230177812) (lf 22541129293829)) (node (lf 133602945179827) (lf 8043645186436697161744) (lf 1044943972449714246) (lf 133602945179827)) (node (lf 135804116164807) (lf 138551887888456) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 107764958199876) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 3408255) (lf 891810587452260388) (lf 5570453523)) (node (lf 16711622839) (lf 8265042150715703230492) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 14965792804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050845) (lf 1099005867393450088) (lf 17249050845) (lf 17249050845))) (node (node (lf 270363) (lf 864790095440904244) (lf 7453313359374526644262) (lf 270363)) (node (lf 1459221259480481796) (lf 963883575726948392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 105014500835348) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408135) (lf 801715506368626696) (lf 3408135) (lf 3408135))) (node (node (lf 88859811120682653817520134) (lf 14631329882) (lf 97863783350322) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8855401024664405458996) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 882810541465698342) (lf 17248952553) (lf 17248952553)) (node (lf 3326259) (lf 1044926379994693644) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 990889780730806284) (lf 155653)) (node (lf 819750800901554310) (lf 16107462768) (lf 1044932977333436466) (lf 819750800901554310)) (node (lf 43435743043599) (lf 9150422830154240180278) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 945860936248999974) (lf 7986913395) (lf 7986913395))) (node (node (lf 9740205152082650513412) (lf 3277149) (lf 97863783038996) (lf 9740205152082650513412)) (node (lf 8929061900174174208146) (lf 7896107262643771342864) (lf 1044956066809086040) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 8043744296414825070664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 1099000917779185732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 89620667195420) (lf 1044932977064558628) (lf 14161436819)) (node (lf 1116998273120780468) (lf 117658213859356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304993) (lf 74773166129160) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 747672307484426248) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 12080144436) (lf 828753598149492774) (lf 221199)) (node (lf 1630279) (lf 1008926169741606952) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 122607492284436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293449) (lf 7231952413996934955016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1098986069003108364) (lf 1597575)) (node (lf 10920940896786378440740) (lf 1135024766928781398) (lf 909828285704781880) (lf 10920940896786378440740)) (node (lf 16175079625) (lf 138550679928886) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 12818513962) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 3342691) (lf 1098986069003108372) (lf 13624369291)) (node (lf 12416622771) (lf 9298122862643030704144) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439179) (lf 123159127523406) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 945866978798223434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1499287) (lf 1116982327450206224) (lf 1044942872669356068) (lf 1499287)) (node (lf 2072763) (lf 11677319208) (lf 2072763) (lf 2072763)) (node (lf 1925351) (lf 122604674023432) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 891787497707831304) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 12215148598) (lf 1098969576329019430) (lf 1564823)) (node (lf 8486466157489772093634) (lf 8264979110216524578862) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 120952655151124) (lf 1925227) (lf 1925227)) (node (lf 3227925) (lf 8560181037701221892104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 120952453365780) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 8855139796094808195088) (lf 9003056044246666379320) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 9298167921729048674362) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641320629) (lf 882810542673657912) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956875) (lf 3482023) (lf 127550597431316) (lf 9731956875)) (node (lf 135802102669491) (lf 927827290380107804) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 136355548954736) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332411) (lf 1044950569250971730) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378259) (lf 1116982328255512604) (lf 990907372917112868) (lf 1946378259)) (node (lf 1564859) (lf 1135007169977434152) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 14965571596) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 990866690986508296) (lf 8658034785) (lf 8658034785))) (node (node (lf 1843361) (lf 981886984287633466) (lf 1044942872669356074) (lf 1843361)) (node (lf 12101532526851584983048) (lf 100067638165556) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 107764957872164) (lf 1957999) (lf 1957999)) (node (lf 3195173) (lf 2416082956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 97859890659348) (lf 10134560903)) (node (lf 32439284441139) (lf 7084360451406527102992) (lf 8560280149878373056580) (lf 32439284441139)) (node (lf 16376283332) (lf 8265123235300205346880) (lf 16376283332) (lf 16376283332)) (node (lf 8121147479) (lf 945863686705791044) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 3187075) (lf 101158828195876) (lf 9731956873)) (node (lf 66524279136297) (lf 100066027552796) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 9298276023513268551766) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 1044956072647655516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 123158389325864) (lf 6789203551122010554406) (lf 8043618171440365453450)) (node (lf 614467) (lf 981894675969933352) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 14965997580) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 882780298319052808) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 13423108168) (lf 9002893911361545863218) (lf 10773348927598900822020)) (node (lf 50033081278475) (lf 113261777895476) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 14966161444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309867) (lf 108856349065228) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 891813885987192844) (lf 548871)) (node (lf 8486322024707295297670) (lf 16644595832) (lf 7453367412465659838520) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8265006136212335362102) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 1044940128051331110) (lf 7986896979) (lf 7986896979))) (node (node (lf 13490004103) (lf 3375457) (lf 909828284765110292) (lf 13490004103)) (node (lf 31339638579221) (lf 117657408552976) (lf 9003056064037875679324) (lf 31339638579221)) (node (lf 66526963769417) (lf 9298122893429356281928) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 1004418178912763974) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243008891726479364) (lf 136350381572163) (lf 891813885987192868) (lf 1243008891726479364)) (node (lf 11585104751532957909034) (lf 136349911810076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 122604673466376) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 891787497707765768) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 981883685752750132) (lf 8560172046994641551398) (lf 778255)) (node (lf 56630687948871) (lf 1135030259721961512) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 107764957872148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 828737105475076104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1044956066809085964) (lf 1335443)) (node (lf 32438747488267) (lf 1080987066810892384) (lf 945857082723811384) (lf 32438747488267)) (node (lf 131956429406408) (lf 105565599039546) (lf 131956429406408) (lf 131956429406408)) (node (lf 66528306159669) (lf 127556167467050) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 1044943972181000212) (lf 9887580933094851559428)) (node (lf 134152768102578) (lf 8855446040869469945872) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 119861129461846) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 1004423676739420234) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 945864778902454308) (lf 12282159239)) (node (lf 2072769) (lf 900818886352863272) (lf 2072769) (lf 2072769)) (node (lf 1990891) (lf 1044909887320743944) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 1044909887320129544) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 981884785264377910) (lf 882806686598234154) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 127558314950676) (lf 7315742763) (lf 7315742763)) (node (lf 3277079) (lf 909801898767892488) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3293515) (lf 91262283989012) (lf 1105927)) (node (lf 1071961176664227982) (lf 837748699420753936) (lf 8560181070686570725444) (lf 1071961176664227982)) (node (lf 16309215443) (lf 8855337980866691924032) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 1004418177973239864) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222795) (lf 3195253) (lf 801731996492808228) (lf 11745222795)) (node (lf 135801968418983) (lf 1080949679992406044) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 8265105228598277226574) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599019) (lf 1099000918718709842) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 98960543219752) (lf 7248478244) (lf 6107127827)) (node (lf 1441187619047669792) (lf 900825483422728232) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241477) (lf 122607492284428) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 747672307753074696) (lf 8657838145) (lf 8657838145))) (node (node (lf 303139) (lf 1135009371618508858) (lf 7231952437086679138354) (lf 303139)) (node (lf 128106595147973) (lf 7379562419573154644020) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 122608834625572) (lf 7584210991) (lf 7584210991)) (node (lf 3326245) (lf 107756703088652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 115454224187412) (lf 13355835527)) (node (lf 63225878454323) (lf 7379517363785671557136) (lf 8560199086184591867974) (lf 63225878454323)) (node (lf 65426915254355) (lf 9298239982621621616704) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798679) (lf 107758515585092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 3416479) (lf 115454224187428) (lf 1204243)) (node (lf 66524816023593) (lf 102265050841116) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 9298239996915272777818) (lf 778319) (lf 778319)) (node (lf 14020102025499227619420) (lf 122610311331932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 18143888187405) (lf 11678277678) (lf 801731999043043366) (lf 18143888187405)) (node (lf 1663171) (lf 13825065000) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 127558314950668) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 990866690986557448) (lf 3252619) (lf 3252619))) (node (node (lf 30239321546759) (lf 1008916278633300040) (lf 909824987169898546) (lf 30239321546759)) (node (lf 12175328519691862294538) (lf 131953475846196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657386792662171752) (lf 105014500868134) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440943) (lf 127550328438796) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 990893079265738764) (lf 1106053)) (node (lf 31338833174537) (lf 1117005968225271886) (lf 8560172056890246201400) (lf 31338833174537)) (node (lf 16040714383) (lf 109963377180726) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 1098983323579875366) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 3490145) (lf 1044936275599491092) (lf 900799099506311300)) (node (lf 64324987412501) (lf 136349106503696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956297288) (lf 9298140907827865796680) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 66527500640313) (lf 1004423676470984774) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243022086335799300) (lf 819744752043212816) (lf 990893079265738788) (lf 1243022086335799300)) (node (lf 16845856947) (lf 9150548916650155622428) (lf 16845856947) (lf 16845856947)) (node (lf 942147) (lf 882780300131205128) (lf 942147) (lf 942147)) (node (lf 909407) (lf 74774038544392) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 1080962877555081268) (lf 8560181054193896308774) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 6715425586424339398702) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 122608834625556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375377) (lf 882780299661443080) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3162439) (lf 2818867220) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1135030264486920288) (lf 990893079266000952) (lf 10994736874783047434250)) (node (lf 1080987069697294480) (lf 109963645616186) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973579) (lf 3260781) (lf 1044946171204288532) (lf 1140973579)) (node (lf 65424633258023) (lf 9298239956233342550032) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 138552827412566) (lf 138003407790235) (lf 138003407790235)) (node (lf 1121531563521933496) (lf 1098989367538212938) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458889) (lf 10940022812) (lf 108858899480612) (lf 12416458889)) (node (lf 2072733) (lf 1135006070465789992) (lf 2072733) (lf 2072733)) (node (lf 1876069) (lf 1098983321566609416) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 74769609555976) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 1080963977066709046) (lf 990893079265738794) (lf 4362346513)) (node (lf 40136939708425) (lf 119858445107246) (lf 40136939708425) (lf 40136939708425)) (node (lf 137454927306954) (lf 134155384815636) (lf 137454927306954) (lf 137454927306954)) (node (lf 3490077) (lf 990866690986934280) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 891803990382395412) (lf 4764803079)) (node (lf 16174817455) (lf 927820693310341136) (lf 8560199085085080240196) (lf 16174817455)) (node (lf 8929206034056095482002) (lf 119859653066816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 990893079265796152) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 3252619) (lf 909818389160312868) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 95667980976156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 8855419053356566134862) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 127556167467096) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 109964249595944) (lf 127550597431332) (lf 10537361547)) (node (lf 1581241) (lf 981890277923356712) (lf 1581241) (lf 1581241)) (node (lf 7047274567) (lf 122608700391436) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 7305658325498614562824) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 13087801408) (lf 8560118010396182773810) (lf 1368227)) (node (lf 128106595147913) (lf 8043645206227906461748) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 12818513956) (lf 16175194343) (lf 16175194343)) (node (lf 3375401) (lf 120952453234700) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 828760191729549332) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 9297978747454954586128) (lf 108858899628102) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 123158724870216) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 1044942878508122180) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 3539325) (lf 134148203560996) (lf 5570207763)) (node (lf 136901614297269) (lf 7600959364060951412764) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827023) (lf 9298276029010826690656) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 127558314983528) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832345243) (lf 819754099167117364) (lf 9002812839971183280166) (lf 14832345243)) (node (lf 1459205866317692932) (lf 16107044904) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642343) (lf 12818087956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 7231925392399170682888) (lf 3318163) (lf 3318163))) (node (node (lf 56628003266567) (lf 14362894422) (lf 9002956961756329164850) (lf 56628003266567)) (node (lf 129207314768011) (lf 8265069185507607035956) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194345) (lf 1004400584578973734) (lf 16175194345) (lf 16175194345)) (node (lf 3162419) (lf 828753594659684364) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 891820483057057804) (lf 1597573)) (node (lf 57728185999397) (lf 1008923977362178134) (lf 891813887195267128) (lf 57728185999397)) (node (lf 16174932169) (lf 119858981978166) (lf 16174932169) (lf 16174932169)) (node (lf 16577880275) (lf 107764957872170) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 3195235) (lf 945863679390810132) (lf 2885804043)) (node (lf 64324987297813) (lf 9150512881256066826256) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 9150666034429723279432) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 108858899685446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 927848735286345744) (lf 891820483057057828) (lf 5838921751)) (node (lf 1581243) (lf 9150666010240467468316) (lf 1581243) (lf 1581243)) (node (lf 1925349) (lf 909801897895477256) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 74769609424904) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 837769597188259894) (lf 8560280133385698639910) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 7600869301964008489006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461640) (lf 122609640030228) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490065) (lf 7453376393276635529224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 108856349065236) (lf 1409392645)) (node (lf 25841409253391) (lf 702640709391581200) (lf 8560280143281303289912) (lf 25841409253391)) (node (lf 50033618214931) (lf 119859250413626) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 1044940128856637490) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723147) (lf 3375473) (lf 7248478228) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 819740897712603164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 138553095848026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 122609640079442) (lf 8389615731) (lf 8389615731))) (node (node (lf 12349259912) (lf 981874339434151964) (lf 990902974870536228) (lf 12349259912)) (node (lf 516155) (lf 12214255656) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 6375505932) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 891787497707962376) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 864793393975787578) (lf 891820483057057834) (lf 10805813393)) (node (lf 57730333745221) (lf 138550143057966) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639371844329750628) (lf 6375686180) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473695) (lf 8560280116893024223240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 990883183660941332) (lf 4764917767)) (node (lf 1974417) (lf 1116971880478474256) (lf 990899676335767620) (lf 1974417)) (node (lf 16443482309) (lf 138551351017536) (lf 16443482309) (lf 16443482309)) (node (lf 9298276040563618513076) (lf 891820484734795844) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 1044926379994693668) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 98966515908636) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 7248535640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 117658683621416) (lf 828753594659717158) (lf 14698111123)) (node (lf 12953526433) (lf 1135012667535654952) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 115461539381260) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 8560036922513145774088) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773132748219717271556) (lf 1008911880586788928) (lf 7748515314347014651954) (lf 10773132748219717271556)) (node (lf 15638012041) (lf 7896107282434980642868) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 122610311200804) (lf 16040943791) (lf 16040943791)) (node (lf 3522857) (lf 2818867212) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 945853783786012692) (lf 40134926016521)) (node (lf 102816619585683) (lf 8265006115321614434320) (lf 9003056051943247773766) (lf 102816619585683)) (node (lf 118211661586583) (lf 7896134315027861192776) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 107759388057668) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 3441023) (lf 909824986230177828) (lf 12013723795)) (node (lf 12953526453) (lf 8855337961075482624028) (lf 12953526453) (lf 12953526453)) (node (lf 106390194929471084095537184) (lf 122606687084582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980549853) (lf 134148204101727) (lf 16980549853) (lf 16980549853))) (node (node (lf 270359) (lf 864790088998453300) (lf 7748461264554416341030) (lf 270359)) (node (lf 15369576645) (lf 1008919572671741992) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227497) (lf 122606686879764) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457287) (lf 8117369107938839773192) (lf 3457287) (lf 3457287))) (node (node (lf 88859811120685952352403462) (lf 15033172003) (lf 1098976173398622258) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 8265123228703135580212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952553) (lf 882796792805621798) (lf 17248952553) (lf 17248952553)) (node (lf 3375413) (lf 1098969576328445964) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 1044932977064558604) (lf 548869)) (node (lf 1035927981531652258) (lf 16107724912) (lf 9003056040948131495986) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 7379562420672666271798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 1004418176765280294) (lf 8255348851) (lf 8255348851))) (node (node (lf 9740205152083120300038) (lf 3293533) (lf 1098976173398310932) (lf 9740205152083120300038)) (node (lf 8929061901273685835922) (lf 8265042144118633463824) (lf 127550597431384) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 909835982755938374) (lf 2039929) (lf 2039929))) (node (node (lf 945853788618670227) (lf 107214463729699) (lf 97863783039012) (lf 945853788618670227)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 74771018711048) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 801715503818178568) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 13087703092) (lf 9002839861568947552294) (lf 778267)) (node (lf 47834058006599) (lf 1135026961187029032) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 101159298072596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326217) (lf 7305739390291907379208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3547567) (lf 108857557303308) (lf 1204363)) (node (lf 10920940888539839889416) (lf 1008926174237950042) (lf 8560199078488010473528) (lf 10920940888539839889416)) (node (lf 15101141137) (lf 9150512902146787754038) (lf 15101141137) (lf 15101141137)) (node (lf 9224480056519836713138) (lf 14965997610) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 111061010333835) (lf 3178857) (lf 909835981346619412) (lf 111061010333835)) (node (lf 134702591025331) (lf 8855419019271705673744) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139091) (lf 131955220676686) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 111057050468426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 85766403588124) (lf 107759387836452) (lf 1761431)) (node (lf 16980074653) (lf 927837185984806952) (lf 16980074653) (lf 16980074653)) (node (lf 1990887) (lf 990866691188293640) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 909801896485748744) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 13087719478) (lf 828760191729549354) (lf 1826967)) (node (lf 7896134315035445444742) (lf 105564793733166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 122610311200788) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 891787500258377736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 127550328438804) (lf 4630814725)) (node (lf 11745419407) (lf 9150287701274697891856) (lf 1098979471933669432) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 109964048269376) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549875) (lf 882806688410271800) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 3506545) (lf 1099005860212703252) (lf 9731956871)) (node (lf 101717107859607) (lf 963856087935942684) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 138554572243056) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266907) (lf 1044957723190165586) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 1134996726765027356) (lf 1098993765584617508) (lf 3959660571)) (node (lf 1564855) (lf 864793387331960872) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 105014500835340) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 1044909887320260616) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813457) (lf 1008908582051905594) (lf 1098986069003108394) (lf 15100813457)) (node (lf 12101532535098123534344) (lf 8855256909476329340980) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584211051) (lf 107758515421220) (lf 7584211051) (lf 7584211051)) (node (lf 3227941) (lf 91262015406092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 101158828195860) (lf 11208302727)) (node (lf 30240126951443) (lf 98965710602256) (lf 1044942872938086468) (lf 30240126951443)) (node (lf 16376365252) (lf 9298140903429819285568) (lf 16376365252) (lf 16376365252)) (node (lf 8121147447) (lf 945863680263340100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 3219847) (lf 107756703268900) (lf 1187983)) (node (lf 35737953542185) (lf 9150404801462079504412) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 9150593986731289870426) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 1044956066809110620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 131954482479144) (lf 7231925408891845099558) (lf 1286173)) (node (lf 680003) (lf 1008916274136809512) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 120952655151116) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 891787497708011528) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 13423370312) (lf 7748524321546269409330) (lf 1368103)) (node (lf 12175328519692063694914) (lf 117659824472116) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 134153237332004) (lf 1974385) (lf 1974385)) (node (lf 3326251) (lf 115454224138252) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 909828284765110284) (lf 155659)) (node (lf 31338833174565) (lf 16912769148) (lf 7748515317645549535288) (lf 31338833174565)) (node (lf 13893197967) (lf 8855301946572114755638) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 1044957720237375526) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731907717) (lf 3408225) (lf 945857082320945172) (lf 9731907717)) (node (lf 64325255864371) (lf 119856431841296) (lf 1099005860212736104) (lf 64325255864371)) (node (lf 12691900407449987498056) (lf 8265123239698251857992) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077753) (lf 108858027212870) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243022086335799314) (lf 878287698908119056) (lf 909828284765110308) (lf 1243022086335799314)) (node (lf 11585104751532957909018) (lf 138548935098396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876647) (lf 105012487553032) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 74772696367112) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 981891933230809140) (lf 882796793678037030) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 1117024657037197352) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 107758515421204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 9002839845076273135624) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3260741) (lf 127550597431308) (lf 1597587)) (node (lf 58827831894059) (lf 1080987068958376032) (lf 8560235107285029503032) (lf 58827831894059)) (node (lf 123159128375440) (lf 8265006138411358617658) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727329415221) (lf 882810542271004722) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1206973497100812292) (lf 3342697) (lf 1098987168514752532) (lf 1206973497100812292)) (node (lf 1499191) (lf 9150593946049359642640) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 123159664394326) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185273) (lf 1044946171204460618) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 108857557303332) (lf 14429642887)) (node (lf 16980123805) (lf 12080021544) (lf 16980123805) (lf 16980123805)) (node (lf 1990851) (lf 1044957718224109576) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 74774038609928) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 981891933365026870) (lf 891813885987192874) (lf 2214830097)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 7248535572) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 9002920909869565952008) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 801731996492808212) (lf 1006706695)) (node (lf 1581231) (lf 864770297587630096) (lf 9002902928456405270596) (lf 1581231)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 101160975851576) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706443) (lf 3277173) (lf 828753594659684388) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1116978477548240924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 8855401038958056620110) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 120959097602136) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 105557613084712) (lf 134148203937828) (lf 3959644171)) (node (lf 1441222253865320504) (lf 12885426216) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547845) (lf 105015708942348) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 6567788562548890320904) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 12885426211) (lf 7305739413381651562546) (lf 319523)) (node (lf 110514274869385) (lf 105565196386356) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 111057050353700) (lf 7449927727) (lf 7449927727)) (node (lf 3162407) (lf 108856348934156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 5905924116) (lf 11208417415)) (node (lf 32439284424723) (lf 7896026197850478526480) (lf 8560235114981610897478) (lf 32439284424723)) (node (lf 48934106587159) (lf 113263120072776) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 122608700555332) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 3441021) (lf 5905924132) (lf 1543675923)) (node (lf 11511056563710617616424) (lf 105563585773596) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843423) (lf 9298276025712291807322) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227553884) (lf 1099000919389798492) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 13087653934) (lf 8117369124431514189862) (lf 51129237020685)) (node (lf 1728707) (lf 14362001448) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 7248535564) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 1044909887320309768) (lf 3260675) (lf 3260675))) (node (node (lf 56628540153895) (lf 1117002669690388552) (lf 8560199075189475590194) (lf 56628540153895)) (node (lf 129207314800843) (lf 136351522422836) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 122606686912550) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457327) (lf 7248052236) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1044936275599491084) (lf 1138821)) (node (lf 57728185999399) (lf 981902377450422358) (lf 882806689282687032) (lf 57728185999399)) (node (lf 131405532717199) (lf 7896107283534492270646) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1098969576328912934) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 3514795) (lf 101162317971476) (lf 1138699)) (node (lf 31339638464533) (lf 138548129792016) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 8855446071655795523656) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 1044943978019749958) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 864780748316999696) (lf 1044936275599491108) (lf 1237015)) (node (lf 16845856923) (lf 8855419025868775440412) (lf 16845856923) (lf 16845856923)) (node (lf 942115) (lf 1004410478170505224) (lf 942115) (lf 942115)) (node (lf 909375) (lf 1098953083653816328) (lf 909375) (lf 909375))) (node (node (lf 1564833) (lf 1080971125033140276) (lf 9002902911963730853926) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 6862999539014284247086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803273) (lf 111057050353684) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408145) (lf 8560172030501967134728) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 97859890610196) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1117024659922944112) (lf 1044936275599753272) (lf 10994736881380117200906)) (node (lf 131956429357200) (lf 8265042167208377647162) (lf 131956429357200) (lf 131956429357200)) (node (lf 112434676557187077582389300) (lf 105015306551346) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973575) (lf 3309933) (lf 1098989367538040852) (lf 1140973575)) (node (lf 65424633258007) (lf 9298275985030361579536) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 123159932829786) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 1099000918181838922) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402568) (lf 10469531676) (lf 1098987168514752548) (lf 101165808402568)) (node (lf 1135012671697354908) (lf 837769590141796392) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315726437) (lf 1098953083654496264) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 801715503818375176) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 1116992774085738550) (lf 1044936275599491114) (lf 6509830161)) (node (lf 57730333745223) (lf 123156980039726) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 105014500835364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522845) (lf 1044909887320686600) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 909818389160312852) (lf 2617368583)) (node (lf 16174669969) (lf 963849490866176016) (lf 945863679793578052) (lf 16174669969)) (node (lf 14832787653) (lf 123158187999296) (lf 14832787653) (lf 14832787653)) (node (lf 139104664461493) (lf 1004423675531460664) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 945847186716147748) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 9298239990318203011150) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 127550328922200) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1335336) (lf 1099005860212703268) (lf 12550643867)) (node (lf 12953526433) (lf 1008911876090232872) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 108858027065356) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 7748380183268449107976) (lf 17249018081) (lf 17249018081))) (node (node (lf 1466531) (lf 927847087293972544) (lf 828760195219259442) (lf 1466531)) (node (lf 15638012101) (lf 8265006135112823734324) (lf 15638012101) (lf 15638012101)) (node (lf 16175194319) (lf 6376063012) (lf 16175194319) (lf 16175194319)) (node (lf 3424553) (lf 127550328307724) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3391835) (lf 882803388063301652) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 105562780467216) (lf 1098987168514900038) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 131954818023496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 1044942872669577284) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 3359103) (lf 828760191729549348) (lf 3422740499)) (node (lf 12953526455) (lf 7896107269240841109532) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 9298276037806919712880) (lf 1843297) (lf 1843297)) (node (lf 16980599005) (lf 1099005865245966440) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832378013) (lf 837768497676632116) (lf 7231952430489609371686) (lf 14832378013)) (node (lf 11953940559313576148996) (lf 16643981352) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 6375637012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326211) (lf 7305712368694143107080) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952419553314) (lf 14631067738) (lf 990889780731117618) (lf 88859811120685952419553314)) (node (lf 1053962173398212802) (lf 8855364995867386429492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 860288695038050342) (lf 16175194345) (lf 16175194345)) (node (lf 3227955) (lf 882796790993436684) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 945863679390810124) (lf 1138823)) (node (lf 57727112224777) (lf 1117010366271782998) (lf 8560181064089500958776) (lf 57727112224777)) (node (lf 13893181585) (lf 123157516910646) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 107758515421226) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 3228003) (lf 107758045659156) (lf 2885902347)) (node (lf 11363716797751741530148) (lf 9298086833846011674640) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104575551798932480008470554) (lf 9298276015816687157320) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445145505848) (lf 1098987173548294214) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10256777044238822162438) (lf 963859940119330832) (lf 945863679390810148) (lf 10256777044238822162438)) (node (lf 12953542813) (lf 9298239962830412316700) (lf 12953542813) (lf 12953542813)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 801715503818244104) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 864791194952532022) (lf 990883184735125542) (lf 1564827)) (node (lf 118211393167559) (lf 8855247898978539700270) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 12818513940) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522833) (lf 7748524298456525225992) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 111055640756244) (lf 2483134469)) (node (lf 61026049810471) (lf 7084252365015470014480) (lf 990893080339775544) (lf 61026049810471)) (node (lf 63227757748243) (lf 123157785346106) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566708) (lf 1044957721042681906) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239495) (lf 3408241) (lf 134148203937812) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 864776894657396764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 131956428636256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 990907373118521426) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808402568) (lf 981891931620196380) (lf 1044946171204288548) (lf 101165808402568)) (node (lf 516151) (lf 963870381587218472) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 14965440524) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 909801896485879816) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813469) (lf 12483584058) (lf 909834881834975274) (lf 15100813469)) (node (lf 48933166948361) (lf 8265069182209072152622) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441600868458) (lf 14965620772) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490079) (lf 1044909887589253128) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 1044926379994693652) (lf 4765048839)) (node (lf 16174817425) (lf 1134986279256391696) (lf 1044942872669519940) (lf 16174817425)) (node (lf 134155184259268) (lf 7896134310629814681664) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 3473785) (lf 91266713174052) (lf 1224996691971784716)) (node (lf 66524279136309) (lf 8264952078723155656732) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 134153237332056) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 117660831105064) (lf 882796790993469478) (lf 12550627467)) (node (lf 1597507) (lf 13422362664) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 115455096930316) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 747672312182259720) (lf 17248821441) (lf 17248821441))) (node (node (lf 10773348927599102173218) (lf 1080969474624847936) (lf 882803389405626418) (lf 10773348927599102173218)) (node (lf 1044945627757707400) (lf 8043681235024925491252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 127556167467044) (lf 16040911055) (lf 16040911055)) (node (lf 3162411) (lf 97859890610188) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 97862440861716) (lf 9740061023700435124228)) (node (lf 6863008549520194945170) (lf 9150449830861283524624) (lf 1098987168515063878) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 8043708267617806041160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 122608700719172) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 3473791) (lf 945853783786012708) (lf 14161207443)) (node (lf 136902151184565) (lf 9150485866255372320796) (lf 136902151184565) (lf 136902151184565)) (node (lf 12987084341976450695200) (lf 122607492390962) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 134155384815724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270351) (lf 900827139937992756) (lf 828753596807315494) (lf 270351)) (node (lf 13490495621) (lf 1135020364117164072) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 6375686164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490055) (lf 8560090965708674318344) (lf 3490055) (lf 3490055))) (node (node (lf 100617059360903) (lf 15033720928) (lf 8560280139982768406578) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 1004410480183771174) (lf 1974505) (lf 1974505)) (node (lf 3424565) (lf 101158828195852) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cee40d933991f21fa299bc88f266b23b43d85333824e04fa998c66726314cbe2f892c110a14cb636686cb0a6508260ea82089823075460840298b660fec1fb80290da614ca995c54b0d5a166a994c18501bd4c9e0a484a2a64b17342f853238b9a07a412253218da6114425d531f89ce06e494884ff263b208c44ac89711294c6e19f82e125214c6619f81e90b9a09140c482bea62b04940e182f7027d4c2e3648151061d4bfe1a286d925f7174c39b52f989de137428352f589e20d1436d8736a5af1644358522d8c4a041414148b38a324c2c2e047df8a7a078a3d3c55d00be0e6a3c1c211252e1dd604187718f8a1db647387828ecb0f7404a41e183c248dc2a6854b24224bec80941e183c23e24889821f0fbe1d949128535247216ac94b87c70eda22cc2e081e11f12444c10f87df0a6a4c5491c92970f921dc43d3877524761b9c91a8457245a424407a829d02211ae636887368d6b1ae438e86b48fbf00e488947658fbe148428e876506c6487420583fa906b1d4437f47658fbe07847c485350a421474889821f07f64a5c3e18765106a4b5c20583bb24394b9e98087c690bf087c94b47dfa62a07847c49013006a46cc0e8801f0eea48ec29a85210a36444c91c821f0b5a4a5c3e187c70eca1db444d88b30f9e48d422b922d06ce182428c8555243a0f2c97347cf8dce17020f0c7752476148c290851f0a3639440f0801f004e025c42f85110a26145c304860b245a474c97a9211222648e48d99013007e4be43e187650f9e1f7c11b92ff060e45fc1438213055e07ec02f921d079e0eac23e847b05a94c5e95e8828a62b1dd42b9855090bf48e442f911286e70d841b952c98a42146c1e983a890bf07843ba85730aa24b2442f53138a324c2e45888e51135217e3ba923b244a404c01f885f22fe4bfc3ef87650f864be297fc1e1236616b40e68097003e148c28d82350476082242fc1e1202600fc8d985ad0ae61dd42a881cd003e14d4290851b0aae084c94b87c30eca226c28c8363243a0f3c97341e18eea48ec29a85230a4214740f09113039a4c2c97a9211009248e4018909100864c4c98a917f0aae4bfc3e187c90eca1dc444d885f06ca16ac28c53158eea48ec0f085230a42444c98592f52422012401893132122010c91c81cd0a6a147428d8209236608ec2d681e50f861f243b287710fbe08d4050885f90be4892989c6090c1648b408291d2a6231b9c31e485f90be0ff20efc1cd03bd4c3e0e6803f03c94c362d585bca6170a7484852f5a226011c3ba92f4a6130d841bd53078b5a16f2422c1bb027507860f09113007e404a0f0c84503c2444a982c3770b824c0e416930191aa22ca0f0c06722fe073c29a81e0a5ff073c29a911303c3084c0f04845a22600840268069243a48e43e1876511361f7c3e7806722fe073c2aa83630eea48ec29a85230a3e084c0fd82af236616b428c860b23a60a1c18382370132404a3bac775108a444c2a79211008e0d840e692390a6a148c28d92970426087c8bf8f8900ce08248d9823b0b5a0de4414876520261f7c04c8234a5d74bac3ef4845a226153c908804706c248e429a85210a360ebc1d983c1243a3e2403483a90802102c9128775236616ac05083eb252e21142c18765116216f296bc401081648742aa805507311dd63e587751062444c2a79211008e0d8429a837a90bf217c46792d70c7a1b9c91a52fd8ee2233c31e52f9839a4be297dd113007e4bd691d81cd25ea4be696d9090a5ef08dc3ef876510520dea97ac3610a6a1f2c3ba883106f54bce341813105a54bc60748094a5df011484852ed908a4bae4728828a5d3179c21852e788160ea2964d11321224b2480952e581ea0442964d2390b56025c96452e3908a23943e152e18a8a01141bd52df8c461b6c14252dd81ea044a96dc547053a079296cc6830262120a96bc497094a48b496ac3670c1203d422452d38dda1e5e07088eb11da1e5a968c113259f1f24966c8bb0f4d4b2e0c7887711da1eea964c543007e07341b292c924760a740f287c30f8e1d943b6884511361e3445983eb07da02c405785c10b7a100426380d90bce48d422b843107ae0f2c9169237243a18242aa8518a5930d9422d845d245a48d424c816f07da02c4963c84511ca1e22962c6a30d521cda2e1c6cf097516fe2b282c700de082a285c5c30a1616fa95dc5ab0b814ace95d87ce800f13d42f184188007001c00192b28fa7049417981368ef31de43e9483b911620ea961c7190be223dc960c8f911794afe4728844a57b1d9441a52bb91ca229a875c5ad0b5643aa95cc8e50fbd211e41b8846a56f049c0d552b58ee2217a454c55507311da63b488a887070da41c148378ed220da959c5ab07d54ac62e092af908a239445852ad8e7a17c23e8c8e70fa14aae2a692a986d20f5c1c152a78bfe1672426c77510994a9647287ce8fef1fdc3f0c8d50fc14a8e2ab858ca543038c94fc8930f3723143cd412f825604bc018412d825a04a4018529d82460484018529b81720382608c07304150d4e19d83529687304417482db05ce2d0a608d29b18220b745ad529b85be0bac59c529982aa05641fe4fa187660f041de8fa0a52f07340f0529580d601bc0d5437586c20dd2949d293252a00d401c8fc4a52b4a4c78c803f1e014a4e01b803d00863c0a948c1b906a1) (ReplayFast.packedGroup 6 0x225e3a6931a80530db4014488b8cea4b5a0eec1cd03b9090e1a0824284670744119423783a208da11cc1d1047108d60e8823490fb06d494d44ff89ce13fa1cac36307290e6e1b1839a857f0cfc15f41fb839e07ea0fbc1cf03ed07e60e781f883fb073c0fe4245868209121f5c36507d50aee19f82ba85730cfc15c430d867a0c320f1c1cd03c508c60e8823083cb07340f2427983a609e213bc1d304ed0d4619d8350869f0cec1a7434d86760d32413c04506e9111e1b38446872f0d8c1cb439986c60e621cec3630739110e1b38442888b0d9c222449f89d2127a251c4e90945101e27684068eff209c3bf4825904e209240bc827102d202e413880a8fe7209c3f947dd904e1f723cfc8270f3d063e44b818e80c3225c03047b5912e1ed242bc89710ad210e44b887c8f3b225c3ce4819912e210a009c81900251f3640c87cc8f2720643c9478790321e1a3fdc8190ff51dce4458772910f222c4434871911621c23c8c88b0f21218644588608eef23143bb48c3918a230a42ac8c510a9210646288408fdf23143f747d9918a1f623ffc8dd0ffd219646e8864907f237441f48bb91da23aa43bc8ed10ed20464768810913b23e444e477d91f21df243ac8f910e9214647c8850901f23e4407480191f2200208fc8bb023d233e45d88ce910b22ec442486f917621ba406c8bb1019220e46a888290932354424478d91aa1e32435c8e710d51efe47287be8ec723943b1485b91ca216a38cc8ff0e3122964818718914723ec38c48a192021c6244fc8fd0e31227647b87188a33228428c489b913e14623e0c89d0a311efe44d85188f7b229428c47b9914614620c7c7bf031d1eb63de818e8eff1f040c7477d8f72063a08fc7ad023d01863bf80608ef71dec03047778efa0182009c77700251dce3b980128edf1dbc009476b8ed6004a3b3c76700251d8e3b180128f6306cc27384ff111e23b43d8814702e223ac36086ed111a23e44078295061f0cf41874311867a0c42250c4e9094111e6275847888ef13ac23b440989da10221f4c36507d10fb61b283ec87cf0d941f3444986ce112227ec4e709f913e627384f889f7139c27d53af83724eba2e1c4f10b854e262779388a70b07549c2536d89e64db299fc56f267d4f5e0db9354a5231d3494853678b5e4d9a99ec36d26794d063129340a5c30d8497053d58a864c3a97cc1bf25f14b2603492c8a5bf075c96f530b867a4c2a3d3c3630f4d4c862789320849b0d24126441989ea106225bc4f1096d0ffe1b683fe87f30db41fc43f786da0fda168c34705a10b561a382d485af0d1c16b431b868a0c6a105c1d50415081e0ea8206841b0754106427f83ae09fa141c1d7050511561b78454840b075410243ab86d60eaa242c4f30909120e2798482859f0d1c16742d3868e0b4a143c1d7050d0a060eb8280850b075c14243ad86d60eb21d4c36b07510e961b583a4874f0dac1d343fb86da0fea1fec36d07f911fe279847e890313cc240450789de141a25fc4f1097d12ee27884ba897313c425c44bd89e212f294cc36d25314ede1b593b6a7630bec9d852d989e64b62916c1d724594bce1a392f28b7f07542df53d39822082c2b283dea7a3049409c47bb8f76063a9e7c04506f14f369ae8378a79703d49cb53c98a96166c9e3c5270cb91f5e46e87d6a78b049c9c98138900b237440253c38c764f061bc883111a14efe0799396a77b1ea446853bb838a04fa9dcc06700e60f7a9dbc0730ade0eb29dac0d1019a00c21bcc36106f14ece294802504114ec61a38679024a0b4a9d7c4e70e9a13f29d6c4db0a0d0e8609383a0a75706c49d4c14702e14e9e0b080c503551ede41387b6a71b06e49c6450189ce14029d2c5d50ba614ca9d1c347024a0b3a9d0c89111b7237446d539f92a24e344b2539d81762eca9cdc5650b354e6638e87250dfd4e5e1b0804502224d741bc539586de0da423243a189e619fc1d08484a72713cc60893850cfe12129c8c1c502754e3e1ef840b07594e36273874d09fa4c741a9538b89de07143a98506a713071428347e790321f9a9c3d383270b019c10553838ada15a439b427583a609d209bc1bb026d4bee3a892faa583155402a858d010a22b6456878591161e123f4d2c10fd14e0605c82448ef3156c30782b50a3207ec3bc88a4a6ff1cec31986eca6fb4dcc9bb537b8bc21774299537988d6124a9bbc1d1013208da9bac3df08220eb2939d27324be0eec925527387820ed49395373a5721e229b8c7250e361ada9b7c73d0dd94db60938482a6d701041bd53698322066c09c536783a2028411b437b8a820dea97bc5410b5a0d840e8809900824bda418c88b10614d960c8819b027d4d8e07a8043053a4b6c9b0d2cf02211ea644587a8a6bf075c09180fd0416149c141535d90661eae40c87aaa6b7149429386dc982315bc60853598b9a0d0405c8242a6af1d041a8535589ce1d2427f53538a8616b40e88099261e08d495c87c2a6a3182c079811104ea4d3e3fa87a0a69b4cb43a78736a6970dac27a84f307594d2635386af0e6d4d1e12680a301aa0fea9a2c0a104691fd647287f4a6874d0c10d821521a14d0e8bb8211221505060a085470a8649aa0a0d1270a7e44a209ec13d032605029a0c10508a90af619f82bca5230cec948437780760dda99fc2c118214cf60ac815507f1)) (q (ReplayFast.packedGroup 6 0x792aa8c5ff04c1553e0d28197027537deaa1834706862fbc1828df705c60b94595554d8e461cc4358554b852235eaaa4c64d066d550eaa18df11af60a446db5543868a0d1caa15547834a065c09c55459c1a1ab470a55438502186c6bd8e15053a36daaa0c301027554fe1a383492a7b019c102553b8b9a17baa9cc33d0d822272a9bc74b036a514aa9ac825114954ce023953186e654bea319296a92b188ca4a46ef8d821bbaa96c04303b954ae0e281270a0e54a638e84848d2f19942458696a92f030ca4b5527a56a1462a92c1270271548e0c280e0a8ef225442184ff02f6128a9edc4c30d7e1cfc0d993db28ed54860b186db097513f63a7864d0d65031e39f84fc818b03140638030aa3f1374047c7572805022e047808b00615476a0f8350aa37051c360830eaa331a0416b55178e9a54560db8500aa2719c408e82beaa232014409550f9022228aa86c54906f1542e2618cbaaa13202c44c55078cce0afaa82c459097d540ea8192430d224a3aa81c68d0d2a491aa80c57f17112e4e2bf8b9299cb16049fc4c8d99ca32342448c930986327a646caf709923232672c48d090e336c2618ce4a9ff199434d40ff820603fc0d554fd88a6138aa7dc44b08fd53e61ee85a0a9ef0d140ab81aaa9af0474a6b54f5862251c6408881ca83b06e4a0e45a18b42146c2d147b38b9a02e43d787b326721e6c4619470a65306bc3ce87b5265153ce94f80de90130474338818f10120af23d6c7ad01bd53c62258482a9d353a40ae827ea9df014c0fd54e9a45a53a414054ed836651da40ac81502e153ae66084c9161953a631184baa9cf079c13182d6a9cb054c0bc54e384ca4c2aa6ec11d29b953860988484a9bf049c24244fd89fa4f6e9ed86eca9bb13ac19e867104ca0af4a6dc80b114953661b7836d0971535e33882bca9ab223427f447788ee214aa69c77f10b153460ae81aaa99f4fc407053e981c24fa40b848158f6a2052a66c8110fd51ec626487b0a997049c9ab54c98812101c2aa948d07d9531e3d487e4a98b112c96c54c38fae08a2a60c14b061d52fe05794bd8f2620ca0a2c7730fc904260848144a97721243b554b98ed220aaa5bc43908c952d642181490d7e063c23784a0a96721dc44754b1a83e4a42a57c35302e652b63da8822a957518c1bc546f828e51baa54c15302aa00c23d6c79b0f59529e3af8506a94b160c03e93eaa9470e142b9807707bd52861c28408a93f1704a4ec7931171526ea3993d6a93319ec39b54978ba2101aa4ac61f0e6d090e2e88242a9271634a48c7690f89523e41188950a01523642687b8a91701040585489889612ec3928482a90f0714a42c1250275520e0e4947ea9031d8c3e181e4a8ff1d4c47d547d828e05ca1e3c83f078d19be0d7866f28ed51ee05c80dea8f31cb41265477899251d639f84fea8e7224c461879b111a4ce405c85cd28e34c94476821901c151be3608310a56f13cc95b546d8e820d4c377946b9176207223bc86508ed51a6058858d0ed21e2aa33c1b927895016a0285eea8cb112c9b654518e965142a31c7cd1065518694f8500a8bf4ce43ca545d88a6170aa2dc0c3081151260d89448a8b31b6c25f4145828a05c2a2bc44b097d19be3608147067a132439f81b309ce2234447880f266a22ec188830f02e205cc37786ed264e02642d6860b01e616f445892b90fea1efc11a82750cde173c44e5455824a0b4aa0ac5cb2829514e1a9941f01bd5146a13944fa81217ba3dbc7b711e9513632386fea89701f49a8544989924f12a0bd4170271511e0ca81a30271511609282d4a887019c1045329a65205caa20c565041150fe3a08352a87b172c203543b80fa0382a1cc56f075550de0a484c7286b1afc25154338176172c070821f0be150c62a1942fa7aa50b697385c0a85706ec0bc41bd837a05e22f9c1630db612f22f6c5f30e0a17b2a14c1b309fd509e0d894258e960d4aa11c0bb06a65086070941f8f3a208aa0ec74d06a5506e3d08110a78b1d349e25419827a505e0928304a82b02ec20354138a96167aa08c8c30be1503e36784bca81b172ca05c3870811502641288c8a80f071c47d5405a7ea1402a01c1bf0a0d50061c383c6a7ff4e4c04a53fd89ba05e29fdc58327f3172c2f853f789fe4fd644a88c6a7e71e7c07053f190a21e529f7c5d104894fb62b293848fbb1f7446453eb81c21e7c2f840e382e6038c9f4c79b0f654f9e95a882ea7cb0c7414253e38d7e12829f0c11327bf003c05853dd834604fa9edc8bb111d4f669eb93d3a53e03829e2c3531046225427f53ad90621ee29d3c7e70f794e4e031806503554e3e3b987b8a5434a849eb5387831e22823cfc79f11914e062a293c2a6c706ec09c535f83764f429abc39f09094d4605d80e0a68f04c434192d9089a0b5c0828284a68b205c44c5331820a189414253278dda14fc377531f86da4e3a982c36126094c6e0ea93d2a62307549e24779839e1de2960c3bb25814bee0ea9386a5b7074c9a852d786da4d1a94dc2e526611e0e01c8782920707549c94901806e044247fc53f26211f3e29f87ce91fb0cec98f48fb89de4eb247cc4f1274d23de36692fa91db0d049c048eb824a4d7a473c33b26ad23960e6936286f70d841bd437786c20dda46ec5af26892356274932691530d8c45448c580864b6a3efc1cd0fbd) (q (ReplayFast.packedGroup 6 0x3daa336c66d039a02649a987630682173c08d80bf03ea0e4c3bb87188ff73dc47d3809907261d8a106c015003200cc024838106fe34e429285a50c120d9c78c8f491e6a3cdc07a853f03a20264b0c823504763d0caf6844710c64ad43fd80130a3209d40fa82af041a3ccaaf6c46908d657b2b0cc5250b4a0d9c3f287e110c21dcc44d844708d20e4caf647f784ee1fdcaa14d399a72584eb098293052a3c62b09cf1f053a3cda69cc2890a5a14943048367050a0a0c18383451a723c647a48f3501ea0a6c0e880992a863ce43f282c110c21dcc799844700be11a4af6c3ab1e7934e62d985b10a4a16940e6829d0a8e0a646868f2f1e3a3c84aa182c10fc23c6c44d85572c323cb2306c37f070201240198019002e00547988f4b1a7234d43068faf1f86584c3e193d52bda0a2414882971f823e0c7c785a32c3614942d885b32c31586e69a8d3907f60ff42eb92df2692167c2938561050a17f497a561380923cc407a8f4b1f8618347d78019002e4ae442d961b05120a447c1961f07fa125c22486032c25587e2969612ac3b0c1caa1561b809200cc79880f51e964d847e15619a692167a699c0f52ab518360248fc300923cc47a5837f070200cc00c80150a8618347dd96191a664f52b0cc7c30f8e4afcb0bd30125d134ce04d854301ea0a5c7c782911f060a242d581cd1a6a34e41b395ed1f82168c2f385bd116222dc95f876310e257ec2008d330b3e0ea43438fa907164de2699c5650ac63d8402f8fa88b4716742d185270abe0a1418a93488c1b16ac2a1809b039a34cc69b83670f121e4c3c892bf11721f2cafd83ed0b7a1704af684990936179c39e85cb26de3f042ce88e90aa6227430687b8ac270a141839612ac2b158c1d45613aa863dcab08d2cd0f1d583e1d38f3cac1b0ea479e560b87563c92b04c00b0735581eac48442ac0b1a3424755ed8a7a079494b8291052e084c7c18f8f1ec20b04af685270415580e96881e4ac031a342c355ffa9224a5a974c5ab2bf657f497485bcabfb026c05755fb813616ac1f555f9854a0a1418395431e3957de18395431e6957d62aa83bb00aa0e62af9c8610fc957c6160820aa9df155ca7755ef8aaa0eec2c655ed85120a5c14182c11f1d57ae1608282abd3218caf3c7ab02214d869b093d4abcb0ec41bc55e38a3a146c20583a92bc3007c1fd52b1813616ac95883eaabbf00fc01c8f0aabbb14340f247d18fa21f126a5c74d09fd35062a4804703c934ee6a08d510a92011c6a78d4b1a7603cc148955a83df073c0f681ef271d52be0d894aeabb703ec3098448abb3209447155d7919e22d2aeac7470d36238c4128350aba71d1c1a84ecb828a23726a7cd4104c608b46a785490a8e56847408289054e39146c6820f00863b2c9b0952caba3149c28f859eab9f4c2498185bcab970de49f384469ae3186c15482809a9f34ec6a78d711aa13b2e0768eca9ae308b4023820f052e078c3e587a92ae2572a6a7cd4f1aa13576ae781e29a9f34ec11680472ae2073c6ae8d4f2ba235c414e95cf118957461a283470c360a9c14055cf81ea4d82ae6c25d0b39572e9728d5cab7f4c04adf55c98b5a1f3aae3c49907d957160b7954aab874b9c2de55c18776568aadfc3ed0162131c95d55bd86920d0c13055bb81360faa716c5ad1c5956e62aa858a908f211c1f555b78fca1e44aa54ecb81ea0d141a39571050e186c76555b581323872ad9c5af274e4d9aad8d2eb06f156be95c8236ab5b0d1c1a18304ab5714b432e55a985223632ad3c34706865562ad2c1df29221622a55c0472956078aad1c055010956861a283471d025584717559f813202baacec3bb2b370154accc0392b01565e3e5878501095656a48858aab2716b43df5591802a0e0aac7c5af07d5563629283fa845b08b4a9f9546ab1703cc14a957d12034ef4480557d8a720a54abe5589a56a20e2a49c53d29261f7aac3c5390d1a4b02ac2c4ed0186063aac1c8370ecd5606042957f8eda1f1494b4e1581e60a4470a52e988020364974557d8c163812abdc5471ded55e63b987ca9af7165c358422d845a35eaaa9d3092aa620caa56d4ad02e155de04d87cb0f2202c2ab6c555072937ee03483aa9be302842d783ec9b6f026c058422d9be237ec11682891b6e383602193609bf736dc021822d0512079429a85490a7a37ec706956d2a8d55d62a7957380920f641c14e058d1a18ea6f8c0f501e638146f89571868a0d1cab7c1050c4a0a1aab6c3d72ad701241c15569aa1a02baab3c7f311495596171956382224ef431d55618c360a02aafd49d0161552e04c80b0aa8716b49bb550d8f1a1f1a96dc3bf06f14b3e3468bee9c2b044496787de9c230eec2aa8055073537de0218111259e078a391c7230e621ada6f6c0472a19351e2b183aa9783184c07d8446845b0d141a38db7045a37c4140922d0c3638146bd88e51c292e5602192da845f233c3e4422d9b6e552c1a38df706922e541a28bc11b6e550c6a38e111bda00fc9ea822f045a1f2c3e3879126020d141a185c101621b7c0b38336aabb1ea40885559aa9a0c12aa1d5472a8638346db85491bf6551602492aaaa8714f46db4df79bee36dcaa795430a7a151caa255439af655646db80432a86556e08892cd0f920792aacc345068e03b4079827f1be1555e2a3860b2aab18ec46995538f9a) (ReplayFast.packedGroup 6 0x3b6409c846b1d360f4caf44d2f89e613d41d783bf074e01a469740bd817a03043b155ed89e613c43f055e989e613c427a83a5074e149400f83feaa5f011ca979308a77b4ef431e55cf86460a12ae3c1a7033204ea121c0c304854d3e0d38199269e04eaad9c4f309e232b42618cb4aa1f05bc58254c38366356427f5439892221ae435882aa69f4d3c12e84ef09e632bca0884f109e632b4a1c81b709ea13bc21783af0332068403b83d907a63b646d68b6f1cf23a6c4138829105e4af443787a709261d14a61889109fe130426281791609530e16c94c2a87313cc546541b87b204e29a7c4ef09ea4d3c2195411834e066409c534f834e13bc0cc84f5085a4b7e04981389f4f01dc09c4f9d8e96172c0da8f679a0e0d4278fc74927ae35669fa85f09a731b24a8794e29a131d2c1a74d07a82220825c0c1b90e9a1afc26188e7114751ac376489baafe02223fdc48b091a2e023f0c36f26811ae614e81e28cdb35649db8d488cc701a41d344df8ea6137ca01460d8b56168e2a095ce8a330a54985441780e650e21c9d3a10d350e463aa86b687031d4435c427781e6182c14a8111269e09da1abd4b90b1507c61de853b0d2a085c2c640f9809203e47a180f900923c6430681f107260a6c79c9613051203d46878d110c12006400b843908c60e0479f83fb07fa125c25684d90956135c22488630fce0d5cafb8f4886af09fc19b82c505860d5c1ac81ab082e1cda1c0c0491e3203d4304837f006600541b3809b0702218c42e92b510923d2429f85ab2bf60e440e88f348723100400983910a310e060248f190726584c14480f50c1200641b38447070219b42358f330a4e154c79e81cf050a158c1838f471e6a14e4ad9439380923c6407a860906fe005c00a8f49072621844268449088e125c23483fd1e7e3d0cafd846b0802583a1c9c0491e3203d4304803311a23d0c1c48f472bd2111c336846b0ac63cf21c8c553072258321c4c5391c090e060248f1901ea111c336846b0ade3cf207cc60d11ca03e2106c05f03f103e607c860d0a8e18241bf804900660054106961303ca1f0c3e4885b119e111c31d84691e5211ac3468f251a8e3cb2106c60d0a8e18240248033041a3c8414c81e50f92233c1c9863a841b005c02481f101f218342a3860906fe0e04019801b003200541b4820d252e1f0c95c885b088e11a4794846b1e4a0eac29387fa841b343468483890a66188caf8820d1e350e262a3860906ce149c1c483fd1e4e0a942a98527039a0a1418395b31e390e2630484970892218c3f387fa81f318342a381cd03e218241bf8381009200cc00c8017002a0d9c00780fb01ea03e478f83890f121f0c45881e5252e0a2414c8f210b460fec1fe92df1e5e198c29385532bf21f8444d85ad1e39198e6868d090cc63cb410995f11e35198e2ce859f0bae4d222d1c54703ca0a647908289252e3c9c2d18f2e8c3f1594af845a39a1a34242d595fd0f9e16f405881af0bce05c42d193351e5a0d5440e8583284e311a1c4c017009207c407a80fb1e3e003c3068547039a18241bf8019002a0d9c21c92b9257e216c33182991e423cbcafc85270c3e228c1fe8f270b5657ec1f687bf080210f41d48f2508fe0e2463848a38c120dfc0248015092e110c23483ab1e4a11ac79446638c12151c019804901ea07943e488cf0c76198c1c98f208cc7006402480f501f63c7c95c86630ff757e47974663809218242a3803303ca1f24467863b06fe0e0429386870ff63ca21c9c6911e5107c6306860906fe0e04024803300321694292852d03e203ec07a8f1f1e32151c1c987c30f924ae44678f290cc618ec34387fb8d1a167c796466385120a1418393771e390e4e2a38d0d1a1214b429281e505120a6414282831e420c541608f1b252e08361098f2d0b3e16742fb934883e31834106852d0b4a18241bf80490066006400a83670cc63c6479381cd0a8e026c1c987c303ca0a24b098299050a0a0c790830705823c7478d9377252e56cc3f281f10ee50e4e29285a506ce216c3df8763088e11a41c9960a8cc7183429286090066198c14a87fb2bd219b23fdc8e50c19198e47280490cc63d223bdc09b2b8d19b61bf8049002a111caf68f428cc70124331866d039a3cd2336c53f0b4a18241b3877b0cda1efa3bdc66300921f0c4628f348cdb198c019820d0a4a18241bf8049002a0d9c95f885b088e11a41d5866d0ec60e4c79e8f9d0a7e23143e587c70f22585a336c09b1ed1198e019853f0b4a18241b381d10cc6046e08d87be8cc702640e880330a7e14b42d2860906fe012400c80150f86231479b961926ee0c1c14282890cd9046e04c81d125724ddc08d8234841b1694304837f070201240198019002a0d9c69c820d04c6198c78c8f491e6a03d429f81d1013258649bb82350cda046c3df466d80923c64019941a82370d9c42d87630892111c08d80bf03ea0e4c98588110ef5198e1068263002a0064019804907020dfc69c85a50c120d9c0e685470cda079407a80f90f861f246858d071e5e3c7495c87bf119e4d4c9bb863d0c76173c360873b0cc6228c3bbc811061d0836024820d0cda03ec07a8f1e8cdb151c00a8019006601241c0837f1a7218240f287c9119e18ec31e873b039a16941b387c30f7e216c2928449088e13a423486bf07561fec3368f6708d6)))) (q (q (ReplayFast.packedGroup 6 0x14249db961b2b263bd46ff83af0d1a3a8c33684f309e252e4232804526824f0c14a8e8c8cdb13cc27886090c16346c9a08e8c8a1315cca5c8ea31b9a0a7429c8ef51c0a234c3e681cd0ae62314a5c42d3a69637349a58e010ae60b4c28494b885a715cca5c82d31d1a57b468d86c31bf2010c10e853d1ab9154e3d492e485a74d2c7008067034e1cbc131855305a6082a2a9d34b1c024e14a218dcd1df614f4148823b1c02388c3368043013207943e192b90fea08d42898e4a893b15cc2a985570aaa5884689934b093a52e2361d34b2b7d12762ab85552c42344c24e85531c021b0c284c291052e3a342848df8ac4f1154232562180ee504277dc57329713a3627984f51d1912762aa8557093a3bd2725c2af058238cc3fcc0f304e908be11781e2893b15542ab87f91d46392c77d849d0d85392e2aa85570ff23a8c72595c70aa6069c0cc813905e6586c9c28e00ab7f3804284c0672be1127634685090a2212723fcc5550aae142427984f10ff2346c22d86192b7e3bec22a83bd01da4e5a3fcd6210ff2589c36147a38eda1e8ab13c5570aaa344c1e185090ae600e410f81e30f961ea43c280850016589a3fcd5c70aaa155c28885530ae6586c700938500ce57c41578e330d8603ec13a87f90f52589ea5c962580860442b10c5091df60ef49e595be893b011c24e4e8d9c664edc6fa4d1b89e613d470393b71d19344e27984f51a364edc6894e4b8c5215542ab87210e5e15cc35892cf1de937e627984f51c964edc6fc466d89e613d433655978072565aac0c0532b0158269528780abd3084c10f8d128d8713cc27a86c2ab2b4af4b04559389e613d433154bd8f0e20f2a5cc0c11a7d4fa66ce87e11b094ebe1db83b31cdd4a860db92a0a75b074429b959299db0a0c18d4b1f99da2c7a060c0c11af139e698286df1cf135f637386349a1b0c1c97b478386c216b40e893ad26d5030606080032b7e00fc29e84ef09e213d41fc83f7003e14943c185e704ba094c2178209075e35f410993ae8f0713bc27a8433085a03640748251075e08246868d7d00a61e0a676cced098a33ca9d7d595252d4d3ea5c83789cf313bc27884e302ce39e49844ed9835e4fa26d8d61b1b9936661e0837683f3155c029821903f1217e29e885e9b0314f494b4cf981d210ba361c5570aaa36e49db8dcc893b0ef49e1449b83721d341a8931d275d1106a5e8378818336046cc80c11b4611046c88041000614ec1d9837910524af41c295bf19f213bc27984e509e213d4361868d0d161a4c6da84591b3a11ac656839b194232bc638849d0936016402e840307be2284049818f036e2a32361cd910082000c29d837910561da4adf84ef09ea161c2f3842d086603a41ef444180061c84397845d1b6a368c358868d08ae3b642358d9c818336646c080031b2a57a40608d911b6213d427993b71afa586c6868053043200d422b8d9d039e026c1b295bf0a6e16ac22087c3252e35e2220c76308821efa060cd99269e36c46cc95e909ea13cc6ca93b71afa073c00195bf008214ec984883106ca1ee436180c109e613d41d783c1074e01a468640c189ea13cc6ca93b71afa073cadf80410a764c2441883650f7220a495f809b07d6183427a84f31b2a4edc6be95bf19f213942f485eb0182084c6bc40c190561da441492a50b1a198445088570812030406181f8abd336540d381992bd23644b0d8138abd3000c6d1809b0a7601041de837910524afc1f6934f8b5636c26c0c199034236046d38179269d56fe27984f50aae15546be93b71b294d3e6da80030e4213bc3978da30d621a349a794d3961a1314660546195fe131464c534f89e232ea203d4d3080d4c3e05d81b7257751840704efb89e613d42ab85551bfe4edc72f4ef589e613d470493b71d213a8e27984f51c324edc7514ee981d210d276cc4f319653b1e70593b71d2936060cc81a11b4e36640bc8d811b613ac629e930e9b03026c00185370b5636046ce845b1b2201049848829106620b495f87932b7d36062d5836509321dec427884b257e1f9c95a88291162576c9b58d851b22153c6c0861b000614dc390872f2a864aec18386df05520a0432e833705f21ada74dc30726ed39e64198793016138feaa594bd06f536b602f855d073135b63b588492bf534be9d0869e800736b40018e791a5e3ba471f8ec72bd23ac477a85ab008a0dec41492bf0ef635b271fcd2f1dd23bd40018e7909e613c41b793411c7e36b402280f306f620cc3d5810d02de35b2697c1a7033236b46978ec71db23a6c09c4d2f800639e40228d2f10661eac27984f106de4d0422c8e3f2c423bea74dd34f09e613d42358e9b07a6198a9a5c069269534be77a80031cf215041b98d2f1db1000e0018ec7269e069c0cc8ed9027211acb0d8e9aac3f16ac24c83e680073bd4b0f8efb0a7e0da4af48eb10b560d949a781a709e6066427893411c7e36b40e9860b01e60a5422b8ee9027223fcb0d88cb11a23a6c95f87bf0f520e340018110ac3713cc27a961a9a5f34bc1d88e9aac472fac56e84c517d1588607982950221587e9a781a709e6066427a845b1d8e3b6409c846b1d36586e03483cf074d5866ab98138ac2f149c14155e9abd23b1cb07c4f309e213d41fc83f7004e58362968454ac17579c41955f9860e0cdaafbc61b050957a69a781a70332) (ReplayFast.packedGroup 6 0x6d47254d7d8a7e35f23c1c5410f0553560229308a9a30104af24e1580863852a53c2f329094beea9f92faa5af0d2496b4e05836e3812a3dc03f252d51860209308955714ec5554381868a0e020f8c55703e1514e1a09584a87f06d4a3d53c5836e4f12991c3412645506e10c94eea787011caef536b836250fa9a0c1c52665383e1b0936a91bb074446e48c5839a231205ec0bd1c1d366629d8d989bdf15246f7533b81324b6e2d68234a52b151496d4efb894a0ff277ac68329c13aa62af85610e6d3a3626c8e8c9d47199c15e4e8d88963a260ac84ba9cf301c41d34e638336064c0bc4e5b8ace0ea2726c06d0355392e1a6933b11d9389e7138293052242ba713d079053a47aa711ce23240e0a748414e2385260a448634e19842255fc03f4e13a7064a541054e09a92a0a12150c2650541381e2ed85329c0b02e4a7993d691fb1d3447e4e038176172c2044e018392529a6fcc5e7086937d605284ad07f937be02395529acb1c7c39386fe91f31d3c358408b838223e40458d4d89e253426a2c6530d6933fe2e58f1e99fb06cc0b94cfb8c1609d2645c29d052a3702555c3b3279d29ee27984f11a9929be2798b0482d705ac4f4c54f034e0664b0c416b8ae605aca5c471190b6111a1ffc46b178105ae0b583fe89330a9c14143ff893214ec16993af07fe38e4079939708e30a446ec43ff817a5044033849905a64ebc29d804506f220a495c84f109ea57b430d8ebd1bb203d40e6939705120a5c72982c12be2081414185250476009c1ff8e2711ba3aa20c2c0f501e638d20b5c0bd282201dc24c82d3275e14ec0228379105e21bc41987ab10524af40748a6f08d606140b584950d0e571c4f484711ba638d40798291272d11c64f484591a8a03b49cb828919fa0a4471d816f191505ae05e8499008a0b4c9d7853b06f220cc3d5846b030a11c4244816a830b0454086828901da03cc6a28e351ba6186c1418297058239320b5c49905a64ebc29d804506f220ac3b4849d0b0e1d24a088829257a13c42b981b302d6061402c88a9080a02ec38884c9098a2aac3268aa88e2313fc53d888d10ea127a0b5c1b300ee13940b584ff111a224c43a879b01c229ec0a484a10e221df253dc1a7033213c4554813b06060b6447e8a7a82d706cc27984e509e213040b784c9098a11841b793411a8a03b46b29397155205ac67d829119fd3596390872f09e21adc3268aab0606514c6334a6f85a6127427984f10736124c248800b00ba0164349868b0d2a04340d98a6f1a9b13146564a6f834e13cc0cc88fd09fe224444988050f360afc0708a6f14f2352617b813a9a8b13cc2788d338c32115224cc1a7033204e477d84f309e234cc734861908aa3724076853d00861264aad4d339df6372424c80430a7a34ca68dc61b0cb9344e02192d103c533f66a2816f1bb9322e4268d4c93d30a9c42640bd9c1215cc68980bd1bfe322ca5c40bd8ae652e46b2853b1a260b4c1db8cfd06c6127427784f309ca13d41bc8829106620bc95e885b0f56233c4378d491c1637bc68d8e0708d611144f48c7d190e0e6c05e805d076e04349bc8693029206cc3be94d49a3713cc278836f2682116468d4def89e613c407a80f31c0e1f846fa4db988b21ac26a4cd6505a60edc29d837910661eac41492bd1a26127427784f309e235246428c8707361314005810c9a93359416983b70a760de441987ab09e613c42358e0706de4d046fa80f31a9205bc0864b13898e2c4a6b2c0471b71357600083789a3737d4abe8e189a270b4c1db8363093a15cc6f781d11a9203046898e130a6e16b468d845d08ae386470380f508d61824a9384469a3737bc70985ad1a920264060803d1cf237fa689c5731a9203047058def05a60edc6898dff0a7601141bc88331a921e4cae24d13834e0664a0d4c8b85a60edc39084ef09e606640d0872f09e215cc6458e0b1a9205e40b78af715f62be424484c328c22c0432686b099170b4c1db872109e61cbc2b9845d0d62344c645845708d6381a689ce190d1a3822426c2c10ef51266390872f0ae60a2414e82970522126470c8e5b1c860b04358877b86aa0c1224cc291052e0a2416984f109ea1dec1db84991bfe39247188067058257c4af6861b05060a0410285251cd2009c183823b07fe388473180a10b5e0d5411c83050fca1a1c43893788933069c0cc813b05a60edc148828908b6117424c84f30332068471d8e3508d605e46a6816f07b22bda24cc45d08b60b4c24c82c11c0e11ac70584f3033206840bc950f1a91126630d84f109ea0a0c01383f908ba116c16983b709e613c44268e071c16380c235849907b23212426c61b05060084102804904a20f6404a477b85220a5c14484f109ea39bc7298e091c72019caf6861b058257c41028ebd05060a04292823b004e0c1c1ff8e271d5216bc05082390fca213422e8ed30ef63592469c83b0f95217e01b95a28f5b00e442f450985820c12169c2d3282105ae0d7816f02d61eb2169c4f109ea0b4c29285270a1219b470080671b9a073429e86c3075e0f6472f80471df60de4414883325721f34469821d1bf20aac0f282911d1a0b0410282830476009c71183ff11ba3a22469c66d1b9a1b0c1ec8e5f008e0ebc29e95308d8703a427784f5085d19b61e995928a130b4c29484f309ea15cc75185390cda)) (q (ReplayFast.packedGroup 6 0x85486f57259f6e3d641098f42ae4703cc9b04f6ba6a63daab90cb4f11fa2dca9cfd39f234245541088fbea73f4e7c7a482131ebd4e7e10f939ea8135024a1256ef87820ed493e5409a8125bbaac7c0a12b1d3d6e7ad8f4504263ef2b8fcfed04223feab8ec05f271d5c6e78282131e255c667f682191fb55c3e8a8821921b5518e4728fb0a1ab44fc10c90d4a73f437c10c91549f173504a318dec92a34e7c4b281b912a11f8e46787e29ebb14f49474f39ae2e3d747a38f33042e3ce27aecf8b043a083c7ae4f8bae1e3e2ab8bd7170442085410d90dcae2f5c5c8678219222d5c5e10f821123055c562a0853b22a95c4e29e85430a92499ab88c56904115c3e1098f509ef318243058f78ae1b182c31e570ba24a434410c8f3aae133dbc1098f4cae0f182431e57058b06341a67ec1b319f938660298e18ae073e24889821122fd5c061768c4697072da45b3848916c51fee3fd8b82adff16142c18cc4adfb5bf410c821f21955bf6878821122c15bee0229380adf3150c0f1549f8b5a0264a4f80aeadef15040a04d078e96341ca1354af828e52bab6ac7472daa0d42b7ad6630afe3562b79c57f0be15bc62a49532addf1d2c2f753f5a7ea17b2a02c74928095bb60dc874d0a022c5698e941c95cf2b9ca6b8b14add70dac1b483deadd3041423256e78d7e052426384a0a68b53b49a2946eadcb53c427156c58e5a5b12b3fc44d2cfd0e4e3a28392adc70a0c297929cadc3066c0d180a725395b7e2d8840d07ed1dde3bb8ea2902f0cf433382df04ca229440588172dbb3a8cb6dc183061d5b6626b86feadaf0564a1556d5abb21a72408c8112a355b4e02f81fa8eef1ddc40156d189a23802b67c1930a0d5b363d588ae977f02ec05c8bbead235a4462e56cb8c661cec0da82e911ce53feaec94fead9306e42804d2f8e8a19942448d2e89a7134c37f565b80be596ab63c1b72afd58563a39614ad7f1cec27596bead8b1044a6f56c3a6621182b60c5ad26095136393871f289958cea4881de9083410c01f8fd28d4300fc3504735a43a48dc1d992108e671cd4399872d05ae06acb1987350e6603f442051ffa182454414891fead7f1994319953911ae1a5ab5ec74b06a15aeeafb933108c95ae60238043213d5ade2628c54ad6b159c1d656b3a0920a5488356b18c360a0a634c7450e8e31a2b57c29321095ab63a395dead5700d401b8fd2a3f347e48a556a98ace0e92b3dc61b2cf55a9e2a1889a993b1d1c3a58c9ca6eb4dd42b383de975b12342448bacad4b3384a898c28ad47131c65b56a18caa3592b4fc5b107f55a7600a801701ad5a6e080831304fd338e13294d697072e2c2438b828edf1cb4a6f85670edd32266448ce3090e3272644c48d09123222b3dd67b08c95a661e08f0ead2f075c4ed963b13795a5645d87ba98871afc621569389862fa2b48c4c718a95a3e1489204ad1b07a4a894d7b8e3e1cb46bd568b90ae208ab14c5672c515a262af859c84f70bcc13d45e58a4e14b42f25687aa72206ab42d5390d825a0e47486ec902b546c0a388149c0f177c70356818c521192b3fc5332cfb0dbc1b5847eacf7075c1b786250a6509ee13d9454acf30a548804703875a01c416b46a18a864a5a23bc0bb08ed1136226936c8d3b1a84381869cacef130422f56758cca1a7ab39c44d08fd1dbea9895250749047e08f876e947f06cc51f4cfd99fa13eab38c0c308ef047423b47b78d7e052437687b702e11a6e46d88bb0c661a6a23bc3870ce211da69cc4e91a7159be3a28500acdb009c01080d6acd704c416b563f9c46389c1dd9636a66f1c7c39686b09a730cfc69c4b8f8e8a2e3a711ce232c7e59ac8ab4cfda66e33f2041c0551c2252f40415637ac2658da34dc6eb0e161a6ab35c295053a4412a6dc33f0ce2536ca895669832212ea23bc4770811599e264849aaccb427c85483b321751d9e3b6876691b322ec46c56638e921402b1fce23208d389e713963ea4e7201415f4f95a4e63e52b30c0472611597e1be865b0aa1226e01c889a908304040d543c990820f22b2ec6e11139596e2ae839c8eeb00e43d683bb00aa1dd2b2cc13105a949d693083b324e908362ae820cacaf413c1499062acab416c148916ca3f342ec14891f8aca70404b1956518362239ab27c8771039593601f959f2a1a4a5ab09d6131e620a447c15649ac923cb2971d2e307d9592e0219296ac930a447bf5647853a37ba3d8c73f0f615916037820aac870c0c2d05641852a40d2b1fd137207a0a5487d563da6620b5aabfc7452afd58ee0b1831aac7301cc10452b3a566162ab1bd6131e95577e1a895d90d3d3e86393871f2bbd0e4e31983930a013e567db8fa11f2958d67d48fc107663e6ab19c313050958c639d86330d3558be819962d852a4332b15d30306f55886b10962b1e760ec479e562b87720efc88e548f8372523ab14c41100e60ea2429c8052a250f1e1e38852ac433d0c89083b5225d210642088deac334cec9758e0eac2b06e4abf55e583721234a47c74d291e4a42aefc4db0dfd5716347928aab7f1374219558581fe1152abfc48d1a5f34bc280555b87aa01a4b0a555391b62302a9fc0fd050554c603483a886af0d5c1bc552791ae1a6aa77c51f0a360b04af88021050d53860a981069c3300e470c5361807e4d82404c4eb10114c162a093049c97) (q (ReplayFast.packedGroup 6 0x1a1c40282bb1d46084c2ab8189022e062c08c88170bd25b3412f8e01060a4e42b66c4c9091a0434b66858a84bf2e245ab81c30272097c03b80e114b505ee16f826502f54c76400880f2db923ee26481b3018d21febc7931d2d791c260c987390e122d3c3a6874116e623ec5bc470990fe2de43848b770e8a520c5b94709b0422dcc3a48708b04321fca418b7890ff1cec39e8b770e132dd439c87090e0e1c040c98117065a2de439f8b7304aa547c2158b251586141c2108a530172608426084d116da06bc59e8b71304605243bf887f10b21284a2d8439070a11ac5b7867708fd608e382873b0e7a1d045bb8b75169e09542128421164a2d7cbc28b6d2ce22dbac10c67905f217fc35b46438c9e190c299581f8692178439b581d86aa444ac0dc2ab02754bce15492f2b033158c1d2415d82c20572c0bc0a307f560560939362ae5f5cbc2664e89b00214cc1f784bc8c2f185c30c8e88b02723d44128352b023158c6fd53578cee4d5ac07d5d90d3160364589306b0170c0c130415d82ba00c2c04c3010279601e18086b2ace7112cb3994fb09021c9433f819b025e14cc1fa84beb00b175cb445803833a12faa2cc16328b1600636986d70a655ffe2258cb6affb56241cb57e98a8a5fa2bfdd7d302de212c44284ccaff35f6c22157f78896328abfac0412fa64bb41bc57cb87ce5f2cbf157f38eaa5e62bf8c7572f315fbe95e956d1d1d22ae43788aaafdb01241e78776afcb5f943e156058f9621c473684eb09ce5812bf5c37910d6123abe9c4ed09d25f4a9f3d3e706f15fa61bc93e70887182427484eb08855f8e27484e72fc55f9ebe788630f9a2312bf2c60909d213ac42d8442afc313a427586092fc20deabf1c6e709955f869f38442afbf4ad4be757dd89d6139c24897cf2fb7216c43457d9ab125f3abebc86f10710f9e27684e90b560f9aab6c4ed09d655b2beac86f09215f4e04d83e8afa305bc26657cf89d213ac07a8444af9b0fa4be5d2bf11015f2633b936caf8f01541cb57c585123e2a1f6c5ab07d95f0e3ab938887b7030c1ed53a783a24e9abe0c3470cf21cdabdfc74b2ef15eee03997baaf7b164c2c78532af675ecc14e829320ed409e8109027076640aabddc56f07515ee671183b71c4d5ede33f8484af6b58dc1dc8e26af6740ec14a90f8af63149428e859eaf5f525414057ad9e0603e47a055558a8e5552bd5c6210c3a1cdaa7fc5650415236646c937e8c2b185c30a8736a87706d43a394ff06a14fbe0da943a9ca7030c9f74e519ca639440d557a98ba207a447657a78cea19cc2995793836a5e4aaa9d5532de55e9638996f2af4704940e282fb02755e860da80bb0e96172c9f5579f8d06537cb1e963905e65962bcec3010b415e6e17d9444af3319dc35857978b2e0e42bcad5fd258e57eabc9d51d01c15e4613382bcaf171644bc5578f8e925452bc6c3f108315e2e2ca932caf131d3c37f57878b021d0c05c87e9a64a1fa4991578583920c0cbc1c12702755e061e98776aeff1c4c2f856419f8a0a547ef50e3ac82438abbed6f70b75190632088f8aef708b46ea82131da9537633b848481130b6ca6e40878112000404357798b9a02e4a525777874a5aa4bbac56b0e6d5dce9b48178aee31d5c2834b338afe2ccabb7c1d504995db600d802301295dae0da9408a8f351e416b4d3388ce34cc230406d80da0e9abb4c5cd2de55d9e0da8352aecb1a84a86d50d2a951a5e2bf85cd2eae1a5abb1c5cd048a1fa4b79c7432de50f6e2e8949707b60912ab3c4ed06821744ab38244aec3547406f56d5836a5b52bafc57f0d3d5d762e59408aeb739e409c57598b023e72babd5530be15b8e0eb8121024a5b8a3bbc069012905f62d983f682f705f40bd8776adb7207c40d8805101e5b6c15e57558e361c9435956f58e865bd2b1ec1311dea4b64b1c963caea71c94ba8c64d11f15d3e2c9858f2659513e121949707b7215c3f8416b82d6000a08ac74b289e0d3a087c56500ce0f6c0249385012a04940e0813a800b0454002810eae9b158c1ea859caaf3073410880532af20772a61c749298549de94483bb24ed5d2e07a80f323b931b63a4873f18d92e365c684c715955d1e2c185eca9a31504a6857158a925c52634c74318d159ce33d9672add7071447d545b8ba2516a94ac03b252909ee33e827a889b19ec22656598d065962b1cc56f2c71559616d9564a96b13a4a5a440789da101a9bad6eb26e95c9eb93974b2e8e316aba5c2e105da308aba3c2e518115cae022860c97075cacba382e505da301a3fdc7fb17055d2691b9113042645faba3cc1b05c2313a72dc4111cb532462c08585192e32442628afcae8b5d1410e821721b15d168a5820f23355d0e8c5820f22415d069818372ae7f085c10e90daa9a7461c109911a9977534c65d573da30248f410991148abf157c2a6859cae7708a4b9cc7d7103d5cde2d883f6ae6b01a472d5733873e3bd2b88c0672e215cc60cd84baae5f220c416572da076414c10990a0ae1f3ff47f88213206107f602f81fca7ef3fdc7f1821320454f062a28045278218fa7adcf5b2e1e087c108919c8ad315a410353a78b5e4e9c46e45ef8e924fdc2f7572b969a2da41718b3aae532d3447e8b66ae4f2ddc5a782e316793e367c691192e4e3d227c6cf8d2e4e083c7af4f8d9f1a08448c257278436) (ReplayFast.packedGroup 6 0xd1c199833103ea0124690821103ba1f0c95c8edb1c4a02649a99543047e016a0facedb1c4a37541448d6127aa1f0c95c83310666340c1168339068e02649a99543047e07d4bbd805a83eb00349558010801b003476d40b186e21192006c345068e353c76f800d1c6e186c6ea8281051237ba006ce250b5a15041b0822d1ac2010404c8dd5001a059caa587890f224ae43e59543267607d40f2400d9c4a35846ea8099008216b46a78edf0a820d84681822d034a0d140d48339032e067c1a18e0b2572550c99d8309061608f411f81f527aa50bc3e587c70dbe1e444189301066e02c405783790b7a0aac0d7873d294a3944158800c83eb073c136826b0f7e07d43b14e0b868a0d0c3e188b103ca204c14486df066d353e7128d9f1ac2383c7058d4f1c6d382e14a80f31bef0114b054d4f8b5a15041b88361045a073cab88d4f1b3e3ae402080991c1e03d430488290ec64ae43df81f52675377614e8d9e9b8b13cca4c4da7a92a0a1a6c6c4671df611926b4c60901ea558a6acc247041135463a1881f1042236c461977f0d3d1ba631885b90dd1344e05d95369a0302eca678e0299f713fca5984a29827509c0a394f4968b4fd49eb496985da4a424a7c1e901721734476945f01c1249e33c86b6901b17343bcc7491ab25e3a2adc9d513a200c228ac58104510bc63a0874719910bbe29e81de856b1cb4b8882d485675ecc8f28291214909d62a4853d242907ce292851d0b35046e29485210b35042e29585230b3503de77a96392cb1016e01f81dd0f961f0c95c81cf26760c24185823d00b609bc15a82b303e61dcc4938543007e07743e393010f961e444b480af035e4c1c0c7873d1141016e55e8b45001b00fc0ee87c325724cec11e85ad0a861f1c98087f5254a1f340e7964d260e06bc39e80f703f6003402d8d690f7903de288855b04ea228407b818e80230d0c1a38339045a34040e78dc502160a2419883331c3a354473d95b5007e16b49ea93530f861f2c11f92b90fea08dc28a8e81023600446c680f319f60ad40f981e90ee6249c4a7896902da0d343729686802316b49ea87c3257208dc3e393010f9220343e587910fea4d4c11e823f0a8600fc1078010823714547408dc51aa2042c1448e7b27aa1f0c2a18e1d0b5a00fcada822d039e0d141a38e2f2ade369c73283670c1255e408d40118b5a0c24185860b056209d4008800b01ee1de41788c1303620bba609c0ad036a2b8228ace1d1cf616b46a895b51b8a042c14493d50f864ae411b87c726021f2440687f5045a4d4c11e823f0a8600fc19981cf1a020ce41a3834305520aac7178d8d1c8a0c2418580f3041e0ac413a85150c1e1d8c02d82f102da344a178c18f104622841788c13284a16ea178c7410e760bc2085c10b1bba371470e8d511cf6550c95c87c32b524f52085cddd1b8a354401f95a91bba3714116834702163a046fb8e45041e0ac45944df79bba36346e2822d2b5a1ab473a863784263852085cddd1b1a03cc69d8dc51a0208b41a28339068618a42a3860b118a1f0c3e587c90f8e4ae43fa87a9119e4c0413a82b50566042c0b3816d02d20cdc70e8e7b0dbe0c2c2d6933b2efa18dc11f823d0e864e1a6eecdc5068a0d1c71795a12ade39944728d8c9b4f0d141a3956f1cca03d46c64d698c1e4e1a694c40b2ab5235e2a195c30d41162e2ab858a902f1744b3848138b5a17023fed49d2a951b0e0e880990ec51a6eb088110821f073cb8e40c19bba35a401f87fd1a52030440983dd0ffa1b0c69440c18ffa34a427884f5102e39cc0608ead07ee1474ab940c18ffa34a440b8e73018214f4aa28002818335a404d87fd1a52205c739803f039a4a5c060810f0d363bba060d54501811a6e34d829d1bed043e3e1885b0f96586c74a836308b63b04769846b1b4e1a6c3b98447009a017c309816b1c1638ec2b295f1021d205e6b4803f0a924a5c3e588311c1e3bb23fecd69007e235c77785470ffa395c7568e2b252e1f2c4188ec71ce6205c1bc4ec7807e4a5c3e181cd09e213d41fb960f07f2169428e8ec1002e0d9c1c187bf07ae12740014e2b807e204c7158e730a9a13c427a83f9002e4aa2715ce2b0132151c01f88171d8e4c76a5f83769d8f13d401f881309de4c7272bc8d71dde151c6b4803f09de13d404d8e571026084470585651d8e39cc40b837710661e4c057931d81b217fc2194ec78a9a0f5c9534e5781360d94763803f039a4a5c3e18e570ec5235e46b8ec789e613d402980551d8d3a8e2358e1091af35a4715809911ae39cc22d8ec106ce395c01f81cd09de13d43b9876b0f961e343d680af01b2000c2ff83d70869395e34d8da691af00fc2a488172a66204c108821b1c16395c2b285ff2655205e1d784f309ea0f041da800330323a52117c547045e5c1a34dc0f501e61a6a409c003042605ac77787fd1b4e0a74aaa868d1da51ff630586090d3738ecaf68ec0861b1d0417488e7103e1a6c40e42a1808e011481b425f8a920efca99418ba57208d20c3c53d043e1eb4a4895ee82f70b7c13286670d821cec319931d0ffa235c47482a1053e1a6437580430a6e05ec409951b061e0c340c3814b0b5a205c2f4810d0f4a4c042de417b8c661b0439d826505be4c7447486eb0dda130433388d70d3214dc3fe82a12c620a7c02196db02f6239c3ca8289055e))))) (q (q (q (ReplayFast.packedGroup 6 0xdb41b786fd1422138c47d94590d82270222fd395018e18a449c89e70a5e14841b4836f08c2130426d84d1142219744fd842709d21afc0a4891b035e109c48d960713ea0714212841b2b6e281c4f989a726de02ec19f811d2d29031e19a80c7140625541b4836f09ba117a4aac52f0a422546a8f865c818f0cd4508832313821b04195802b0372254431480c70982130ca6c89fa92a30cac015898706d20dbc4a882d92cee126a4a8c52f005e0da41b6895105320a2c8fe928124c60a146f68307105228bc8e549518a5e00bc1b4836d12aa48441428ded060e20a495c895092ab474c149923a92a348949b391b292230da41b784608c230bec14140a1a1de0dac897836f22860db489d8369224211d4297802f06be074405085af12221f949b38307050a440430880fb06ea20a495f885b0ec60fac1c78bc08c230da4308912092230da4890883112220dca308c045208511d63088fe90c220dbc8a1847505120104821892981ea582c1ba49118a824532308d7c508eb0da41949121051211d430887c312225ae40f2491186d22444890461186d2448430889118a864982308c36906da494c4a89121039a0dbc92b836b24960d7c30893b323165d0c2ae92110f7e18243099263054e477a308d2b9047623748e1447586d20db49298951005607341b7925706d6492c7358e6d0512046c03b835f125257bc129825112b6259c4888403080a1d2cb0d81b52f4203844af85550a7a1e5423a81df113a1f0c30887be92a316ac930492992aa25c4130842506660cc44b2896b125213244a8497181d2046a294c0390a86570c94b411b823614841b4852906d625c49538f94945f4ae49b34a13a33608448a549c9843e086486c497388ca1bf423049718236279a4accf7b05223ca24a1c549252d24762e685cb121f25bcaf789f2919315042de930306ed046e4ac836b06d20f7c2ff890f119200ac08d89d5276624741819702923b0ca44ac898705ba5e8c4d348c9ad92243c20d89430e96109c1b5836907be15cc4b8891d0b9617c446488251a1125c67ce89f292870dac1b483df0bfe281a491c12505f64eea487c36b06d20f7c2ff890f124600ac195832d06520c744e4894292470dac1b483df0bfe243cb768a2e921f0dac1b483df0ae617fc4878923083e09641288a130056046c9d9896512e6030c3a59325117a4ce499183091365248e48789230e961cf4015832d1469248e487892312e20d2c491836b06d20f7c2ff857304c257bc5098f9d2d930b6409e497186d60da41ef857313aa00ac4b985cd017225942f888bd26724c8c98a89b2921f1d244b896c92f1e140401581b304b20cac48749718e920dac1b483df0ae617fc44988c30be217342e596d3083e09444b856d3886657bc4b756cd8aba5b4a46ac8d50e023b3aa79c1b701bd11b623684a0a59706dca7984fe88e72284236847325961282b38c7432ce159f69e984feace302ec2e5858127d559be164820a8bdf06dc2f74a39ae32087cb8f49d5849e27524e4ca39132e27243d88a2eacd71d6ca015631891a5bd2b0dc36b06de58460938480ac0f19dcb3e455b8ea65baa015c02f004a00ac00e855aabdf178c1b5836d01aa1062af1c5d7083153660ac94d8800f035400355c58b2e5fcaadbc2fb290953de0dd94f6ab6b054467d55ad824e5502ad5c019002e05d40b255a985d2523aad0c2d50ad61a0c6fd43c7878e516aabcc2f72cb1558e0af80a696932b043d88b48aa6f2d240bd8b6aaa6715ac33b8dfa85675ecc1595511a17e410c149907ea9eb19e427e54cf8e9e1adaa5fc51d2b553b4e0958ed2a967028c2da54ab8e5a1c7c35b5499ae265c548938537224952468a5868f229d50beae29286a7eb1c7424153cd8ad619dc1d652ab894a138a954c68d232141ee27184a508c93bee62b848918a53bbe88b868d22353bb652782e314953b7e07796249db73fb40b790469dab1524a554ed38cee120a0eec14903b93b3e0d984c509fd3b1e98b8dec9d830b945e14eb9836e59ba756c1252c893a569e680049d031a0cb3542b3856644a273dd5b72a8539d636c831a9ce70994a71951129ad10fe02a8367257a1d8c21f8e109ccb581c7084e57895a0592728c24d04c1391600f8017012938ee01a8537258138de2058e78885f10bc12e842c9c5f3bd422a4e2b84764cea255c5b309560ff2712c40b2f753876bea88389c2b12ac0be4e0b8bfe16826eec565254d37566ea83cb20f1375683d90791b3f578c2058383002a005cac683a89ac3007c00b92f09a9f102c1d44d218bfe10da681c7a900091dd602a83b908d65ff42224339834606540488138861319e4bcd41f58cca122cbaf41dd836613149aa94b30941016e10f8774801b35840fa8edb1c4a02646ea800d007e07743e58791015a03643e287690a86016c11681a5032e0d1c1a4834304c2179c2ff8ed50aae16243438305027507d671280991baa003401f81dd0f961e4405680d906920d0caa8977a83bb375476d805b045a06940d48197033e0d1c1a181dd0d423b7c107977b1ca21ab4182400d9ac20034767816f1b3d07766ee93d4801b059c6b0805b06860d1419b86fd1dbe3b6c29f86df001a00446ea803f1bba07943e488cf08ae5c1c75c405b80b638dc0d28197054a04ea02dcd611b3e37540218289001a0044681822d0672) (ReplayFast.packedGroup 6 0x115423286290d5a1a9432785710e6e14cc35d86d9101223f462e873f0dda23cc44a84f909fe121c0db8a789013247419d88a319d231146008ab1185205440da826510123382451c74111460d3a48ecc6317ae30346178e7318c9246e0d193629223068c48844bf834612fc488c41329b921963a69792897f219420e8421097e034c0659447012a00640248325121f138c6994907899223f2432c41d097e175c3aa80d3019606a40d1819509ea219439b86a50ce604e404a80190092589a432c5ff0e4a5d4443248ef8432435a43bc303066d1b4e7bc8f830c263eca087c55d021d12fe00e8877097e1c9436b86d32f7a0bec06a85d70eaa034c10286b10c86104c2b844bf881e21dc2eb87550352067427a84bd097e4d2439b86a508ae00742a885b52f4d23560d981b1035e29f243bc40f033a219c43286cf09ae12f2433c1d70db60c6a432c30306020cda40ac74b1ecd1eee2a283788f6f405c1d9900c8f5f5424a89477f8e9e501a3b3c87d28be23b234bcb152a2d0ac67b182b11e99184694f887c8a5f0154040443d8ece02121c6c38d087a4e3a290c58505ca5b1a23cc7430d2d11ce81a9065052641ca050c1b727a5007600e80a0888f0b74b46442b898a06cc39f87b6803b00744884429833604ea1b7d37908d603ec30997db088d0db62168437019610621b5c8f30dd90da624a82a190d60dd20bfc7412f2501863a585f0803b05fc29784eb003a098c1b4836f140612242438a0d13ce4ec44d3867100c2280c260836906d6284439f82a1140e165c1ef841d085201dc4f9891b017606dcb3e42a19406284439f82632762269c48e82a109c614844c3826506462702150c4c106d20db41b7945913825a04b42417f8c22136c297817f084a2844213891b140e247439e84d113f61afc15084eb0982137449c81af029252d423942a1817602e4487417f8a5e007426d826313ce122c27584c109ba134449c8a0d13f628449d881490d7e269c19f811d0ce20a8448d842b0846281c4f9891d0e7a0e1c44e889f0e321ebc40d88e910ca215423c940d28b603ec309817f0f7625ba150c11d067e1afc0a481af0efe27ccaf7842112de281c2e680b90e7a0a823bfc1af0ce2047419f86bf029213ac05d8387296a1dfc3be882311e6219c42c87af08f2516c20480fb0c2625bc38287bb93aa594411c8025264e05cc01e95648c230cec1a089d512dd14beb0d89f48a43194c9ca446da95a5d9a150c4e9031e1eec450887708d901863268464805f225442188d4803b586c00e402b8cf21aca00ec061051214bc290801d0d0e4e5437e865c804b06c40a48170803b007416c8061051214bc29093950dfa197401293b105420d54015802f143228ac4d794d71002206c94896511452137449f42a180c200749ca86290dfa0a2429785210cba00949d882d9060600ac3088815144a0a84a6b481589822e0411c88ef11ea201441294d72ca2287426e893a8c2313044dd8b81047226cc47a84dd104a594449742a18982200c40088bb10364a4411c8a3509ba25240d8834c84731afc3a086ec805f0db41b7945909b20cda012c289272a14bc29086fd0cba00bc308401d80c20a24297802f06da0dbc150823905060a14a2c801d144224ec50c94f5144a4e54adb8629038a4f6c50e401d8a5e0a240178285060e0dac40a801d004a241c4ad8929201a0a5c7e7495b86d60db485382972435241e8d7829720d500961b4836b24160a5c84d401d804a0da400e836b06da40f488e912b21d23f94022809b0b5e08dc3f28791106202bc1ba80d9075e0254b10481586d20db41b7846b102a256c88f9041227243b41d88907104d256e1b4836d06de0a5c7e8909d216241b4494c09b007e15242d793092b5e20a2483ca2f105120561b4836d06de488c88890112362483c04d85af046e0ec49758dec8473018411c89f486bf06bc40a42a180c20a24260852f0a4205dc26e84d909c24e5432e8629054208e45128a1d14321cfcadb86bf13561bb4474880f29c6270c18f802b05b62e02150c52f005e573a11cc36b06de08e41508297239e11ac8e842a186d60dbc87f846b21f508e61b5836f20fa11ac83c406180c24e520a6d4712a350186297802f0a4218a437e89290cba0a84141828505f6266c1b7836d28b2263c35f83072c0e262c48384c106be0dac0a6846b08de10f44ad8def1fca40f489590e90082026c97b85af25ca1bc43d0813d061223cc95c876300ee079c03080bf0471256e1b4836b06da407488e91bd2492426c01f8111298e4d9a0a6c99b06de0db4a2c898f0d7e0c1c2608369029a49448e0901f223e4d9c18e92b92b6e00ac3e181ad27aa51b20a6c99b0d7e19e4260836f12b625fcbcb899726de3e2c4798fe72082210c0208375094220cc0a695e692b7581c4c5848713261414adb492985520a861b4836f12b6257c23582a121f2400c83b803f2e964b943d092cd10b61f24aee84468543256c4af82a1076224a47c5903692530ec4494495f86d20dac8ed90fb20f20a842a494d526ba4b924adc36906d60dbc8ee90ff23ce0ec47c5495583421cda168c67905a123ee95f882928c111d695c980c88bf44bc1d9914a8237073401f809b2901031e2a4952e814302841d7811b01d2046c012801d01290286050847506d20dbc063939508be118450186291272)) (q (ReplayFast.packedGroup 6 0x3a44cd8997133d266e0478a2b047e07a44cb89a3125a5c144da4719934a071c04781e903aa247479c899b14560b6411e825d132e0c044d1899f0e3224524f2c07d10f92696291852b254d247e0eb81d505ea0b4248ec0230036097404a41c7934a247c558835505b2071c047823b04c22474047852303aa14ac18484250b3e28ac11e895f923227444f2895f1415071e48f89a5024a071c490c0e90271247e5588355123e2774490825d13be1d2404785cd03aa075c4d28e8113b20b64092830905ae278432f84890b025d5c34f492195620d5448f89dd03aa075c4d28e8113b20b640478917017206dc18489e10e8a1224697850104324f4a48fcab1011e27bc0ea81d7134a3a0416c8309143e247c05c8865029e28c248fc921124a247c24496ec943f26940ea81d7156227bc09282d70e4a1c7432f83091d020b6410c8a23124206e450f4a2380ee06d41a6881f1046206c46d87b5101e287c4c88a310e8e1a64314863314664d8c1928a070dfe25044e38a27098214649d54a1f869a207c46d874d28ce13045eb8989143e1a6431486330dfe288a5ebcd2f1415286e2e1833693df09740ea81d7134a3a0455882d9024a0c240e08a2d25be27ae50d89ef13da12244f54a2dadda28b45188d090b02354250dca1b091a121c50f4a1b9462122c50d4bb5811e109c4d1858300c12c562648f1e9563264c4d24a7da12a084c81c4a79811e245405c832b066a267c0bf89b8934b023c0f489a4947307545174a3584ba042c517c0e91e7128ae0ea8a29adfa5c2479a4a25842e43c2510c597143b19dc1c84a19a2ba084c8db49559fea084c80b419f833e25524f9c51f13e528460da8350941b1d04bb3402f898a00ba030c5cd00c11486333852083eb1d0c0fa4a078d9e5b6243fc1b910fd28160da97be94070464bc849fb81764fba3b7c1c50edd250e02389428c8319cc32049f98e9a31b24fbc3cb1b3d27d600e823b011e4ed24f9c5272cf51dbeb62876e93cf13aca6d40838776020a4eac1b50f2a1e6c99c882111da1c141a8471992be26da15bc7f10fde063c15b87189387173c72549c18cf25d4244fc12505ad0906120889e937f0a4caab49bb926613244ee49ad8d761afc360969690cf26e44d68867125926b6496899d0dd619ac4d649b382b21364a15496d84ba148c295896c935f265c4dc496d884e167248ec02300362472047c96d04a2023a4d5d7452e9108560ea89ab303a085486c49ab83aa086c1aa9702934f16042f8499b83aa0d5479c499785e6264e0eb81d52745263e12984329317049ca6e49878c9a1ad249fd049051a441a047c08f12da24fc219825312d9260e05d979292ff46149218213223125c68bf8213246d25be05d814e92d706d4b5e496785da25962c0881492bf01f40a7495b94725c6c78149518a62148c4a84949833a50aa485c1b52eb9023e4b6825112da023c129893f0861023e48c896d011e252449a895b141e242c3a5948313a1242e49a895b141e25b449f89f10b9606bc05d890b03ae0754127832513a2255c4df942710462084a048d070f3a215c46185730a6e15e49a8943d28665bf410c93a706664334136898292b725b449f89f10b9606bc05d890b03ae075439e824f13a2255ca28936b1a0e16e441188210ae616042bc879d10ae230c5059351287a50cc03b96fd2e2e08649d38923060243344d282691305023e49f84dd011e25262128a04927f03542f1976e811f023c49f976f0e3e500a49fc1d703aa068c16b893b8e3a4e22047c9f10b9613b40df891903ae07544d2893b049a067428384df011e380439c871b141e282c4e8831b0cce06d417183512d0e26fa49dc71f25f12476212809491eb11d499d486791ea20949b546eb898e08e2335c16310cd0ae6a13892c83071774126414f8e8e5e4a0a5c6772f9224bc65b9751197a049c0a587590d56315409d81bb28922c1a0a5c65317d2193c31486772f9224bc65b9751197a1cfc0938485070a13cc4fb86b705b20c0c17d8b7118aa307460881b906a2208c44a879d10ae247465c814b2cfe0e8c65194ed28b62c1c5da936304ae01dc9a88a8e8297207445d881b101e207c40287ff13f2169497f8c3d04ca1b04187814b029e0a7cb6d86eb0306150c0ec866b03de0ae248ecc550e7e06e41a888211186208c42b8677024e12141c2893b18e6532c6518e03123a2a3c1288bb4927706e42c1932527f220545da8ca30b8a24e606a824c925f1d5c6dc97c29253049c0e1830302752476061823b070a58e4a2d88590fe620949919291183a315417c96588de706fc9fe46f18de61c0437846118c22545a488ca5d14ae122452d4809803a1934392978b11f113e664d8afb098e323a25fc5570a7a084c2c64339853a231402192d0835319d42b840cb803a032c06980cf0352068c0ce84f50eaa175c25f84f90a625eac30a9495020e00c40d1833926c623cc23244f9803a12fc21085d70eaa035417d80d3040a0c0c18082d9019606a40d18195033a02cc27a8911083a104c27c93632eda0254479801902f2130426c84e108aa119431486ad0d4a193c39b85710a661aec36c880911fa2f346248c07189639cc615491b91fa2f3227cc1a309f24d8c479c049012913e600e875505f60814181830105b206a40ca819d0166246cbb68095003205e426084d909c2) (q (ReplayFast.packedGroup 6 0x1fac48048c983ae07547f990cd22b6413c01e950d118909de0e381d703aa09dc464904f0d0e07544849032921b5724aeb8d7c921307544df8901807e3f1a464c1c703aa418a13bc0bf0046071c180827690cf4364112822312020e2213bc7650d0e0d5416c81d703aa25ec49581b1069a207c41188051086544c4c48677024e5f24a788439131a1c6413b8fdb1fe61fae02189be84ef052401e816f09421c2c364827705751c663b281d703aa43848ba8ffd2e46469205fc023038e02fc17d830112ea1fac3b287188fd7232405f802306020bec1aa81c703aa18a4356890d1fb64374326886703761fac09c80771211243605f80230d5a0c0417d8975038e075c0ea8913052224348b84913817e008c35681c703aa417c486c21f0c9a242605f80230c520d5417d899f06020b640e3808f13721d041a7881b2672394c4d4886714f2097420f89b50b06268a433c99f066e0c1c43348c9817e008c18082fb12ea071c0eb81d521be085610a9172902300fc0eb81d50522456c73d92f702de459c22e916e8fd70754819803d2196059c731845d1c7e43423b2c1d703aa1d94870829122e91d960eb81d5053a58b238cc1d703aa595c819466f85223f1a10ac29120c102fe05f89b7011e071c01182d906aa2784291881b2672394c50a81d503ae3a0410a825d0cde108c516466f8846107c4f545239a120d3451b81b504ba249205fc02306aa0b640e381d5017e267c1828747069e0a24155881f0a4619bc3eb8719044a088c870868d139102fe05f82148cdf075c0ea8fdb1fe63f1c5ca8ffc8a47075c0ea90df22e641845ca91a485a30a4482642b985223e2a10ac02306aa0b640e38215011e24644e889f105631744725421580460d54047823b04c21074011835505b2023c48c80b912bd02fe09280e9038204e2011c023038e075405f90cf0572085415882ed05a20ca44c9897485a3075c0ea93a3133d0ac65f78997136d085601181c703aa02fc86782b905d6264c4db40bf8046071c0eb81d5042a02fc15c91650562071c0ea8023042a02fc15c91850a8645742d68ff503ae4594047823b27aa1f0c3e392b92602550c13882d10a4609840858329230616044ca452383aa1dac8ae42d1811e072c5f78925121a0ca43df89c313c10ae616e82e505c22fbc19489e0842b008c0ea8a34817f264c01181c70a62075c29181d5136e02fc12d8329065a26d408589750cba16048b8829305d6491205fc08f122a02e401189b7038e075c0ea899f05da06d41a6874722ca3fd48c28e4b103e1c6438988db05261a6410f814e8047071c047823b03ae008c0ea801b05a2085405f82b90cde086c10e88110eca3fcc78287eb1ff52046047823b03ae008c0ea801b22e63d7c8d087eb851602544ba85970652098215cc25d04b226d44cf82e712ea247c198892d057220844618bb5289226c2337c1c7011e08ec0ea89150fd6267c13082e712ea247c19883210cde24744d1807d1e651fae0ea81d7038e43341948975051a40ca3b2c1c703ae008c0ea801b0436087438c828b05ce3d3c8b8899f04b21d9238cc543007e25d49ea833306620ca419087cb0f8e26e4496899f133a1e44980936b1036203ca37871901b2567a38cc08f04761dac13040bf842a07540eb82d1038e023c11d90cf22ba3fd48c28543017e036438c897527aa0ca43e3826126021dae2f393068e33071c0ea81d722ca433c158c29120a102fe0ea8ff522ba0264867803f230a075c8b28909011e072c48a825d04b21c644da899f0f121e443c685cd1a124ae43e5881b2a864f5499c826b048a02fc3b54215838e075c0ea82150562433c8b2915d1fea461401f959f0fd31e243c892b90f96259238cc1d5219e00fcacf915c8563085416e82e1056209644bd83330662278c0ea8a2f04b224cc047825d13be17342b9896d1376530c4ee42b192260ca448b4215838e075c01181d50036036438c82dd0fd60ac486590cd21be085404a83dd07b20f4cba290dd21a21fa4869421583aa071c865809921be075c86680d9011e08ec0e58f391e6626942ff807900f60f441eb8261042a434c9a18329063a0d8ca688977105209bc3b142b181b21c643f581c703ae075410d88111e9e3ce41588f8d133626941e883d71eb23d54a688f52902308743f581c703ae008c0ea801b012a0f74ba2917122c246841ec83d313364634a6891948fd7071c01181d500363f6c10d821d1e0a1d947fd42b78b5a0d0401f854327aa50c43e187cb0f8e4ae43c893012a86552c2de86c1028e173439e93230fd60adc408471981b2071c0eb802303aa006c8b2915d1fea461438c8095119245fa4cdc82910664ae43e68965aa8609949ea48c987ba0f4c1ec918322f245dc3f4c55506c6534441492b9275a09c4aa14719838e07548c2915d0b5a3fd4867803f011e02e47a88f39043e01f44d283d722ee4c14464873d0fd1071e0e38321011e07a40e38719123f0ccc4d74719923e1c640e3808f03d20974198866f8bce0a240e58997084a2424496899d122a19bc4d8491f838e023c0f483310652247c16c8301132e267c49689b5136e06c42e68964923f023c11d81c706520984198833303d2148c295899b0b3625b448f89b1133e26e4a24892c9337023c11d81c7065228e413047198e3226940e3808f03d208ec198832904c2) (ReplayFast.packedGroup 6 0x271c1d793e707fd278616c95c6934726e4beb937890bf0a549df4037806e021442f89a2931b03cc4c647a38f4658924efc46b137256245e049dd9c620a446c849db86360cda4ecc5650b39275e0d381992a81274624e9600939b097447949cb8d5a382a4e3cd95052238ca4e2d3af09e613d47378e5f0786198c68b49c389862b224dec0451d2926ee10996f0937311ac3d349b789e213cc4bb87e112f636724dac54705265c324cec6090c1626746e949af8b5a36fa4d6cd030f952676af68dc0932b009c22a498f8afe160c567498d9bee4b824c4d5931d21259627784f507ba3ba2394c0530c8513960f395e9043234420d0ce3508d638ca044c08909820684a15424583ce0c22044c08909821ca439089af1329022604484ef09e213944ca832d135232ec04489ad131209144b244e5811226b4278832b066a266cad9898d133a091624495a8811313bc0448c3f064a0c8c4ca408989de26b45f584f5194a0224548898f198209145db824f04a62dcc62b8cbf05d65d62122c4f309de32bc4d68beb01122a444c78cc10cca13c465b86c9067a13d465284e50ba226d412d8c57036a0ba43a3953506a1022627784f1196e1b2427a8ca509e632bc0d3872f04ba094412c8cbf176e315c5b985cb01861d2c17380891a12307c40d9339101e0914a73930a931f13bc27a80d9136e263c5db49b789de13d465289ad17d617444da825b18ae2dcc1738e4b03ce07a41848c1e936b036427784f5086526c61298bb6935f193437f49ad86660cc44ca49a9ad6e2bba4d1c05305a5267e0d381990d5a04ea4ced50b1991266e62a84c318b926665bc84c316e1265e1758ac2932b13bc27889939326330c65b84c71611264e4c88b0f09862c1a4c8c4c5099232f24c6c4ef09e225164a28bf088e311c471c498989de13c4b11497b9d9a0a746e9497792ea36d46bc82931b0925d66458e43052237aa4a0c941180125b6304860b1cd257b4718496594f629ba4afc2d505ae0bcc142495785564bca4a8d6b3053a5aba328c093301119163288645048119eeb1c8ef4825719ec0958480928f152c3568d1a928b5a4c5f5494195be131c5fe46e39042230c39e85cd289254ec37185f0927b199424596ac92670a7483a49318cee1aca496d5970f5924ae0dd8429285524963a485f0923f01dc09e491d8172200a433c4c710cd246622584808dc716e42e681b701721d2427383411046206c44a879d26725e3c27f80e101be4d6412286e3006a0f0c10c80990aae22743459468922f071409c4915876240a2489c02312ad24361378138921301c472649058e9250a2480c5cf02f12346a0c93629193034c018486782924f8cb279650902305240d98cfa900706dc9ec467b88fe3bd433d82828003000400581108fef14ac2b285630fdf01d401847e9862e0cda3b2cb99179a2f445e1881717a51c662688507032653c2378d3f32de5190e01b80848acf159cbba401d803a190a335c01d1d1118f600e98008c430074b39415d803a05722e7c01d295115ee00e974e8a670074bd34523803a5ef2215c01d2dc10ce600e8e068117007404540c5803a0312185c01d26f50aee00e93a4856f00749a64277803a4cb2096c01d025909be00e929c825f00740974031803a00c2120c01d0a65072ea3586f0838f59047f8414b8c42129c22a40bf8dce142a011c1d703aa071c01182d906aa02fc15781cb05560c1435286ad048219340a590612066413c7e3904d0fd200fcaa5414b8c52059c19b866b0296278c4ed84c708560adc4ee9513125e5f244ec4241848209bc32681670d5a0aac31482d9066e19ac0a589e313b6131c15b897b2a2609dc4ec84592f910ade4d6808f1006201c45d87ef26de1bb472989df0e7e275c21089dc84ef07547fc90db1022467a0a5c62903620d3440f881d100a22eca89814b0dd6283a0a5c14b142d09be155862905b209bc13b832312a226f44e689c7170226cc4e24277866e24cc4a3866b127a2e0435f894111461304be1426f864a0cd44984241855609044e8864d060e0aac31482d9066e254413782651332264436088a30982130cb6b898c84df075c0ea8ff322e6456c01e954b1c7e1e3c8b392cd08b6043407a916a84830c1c0b39548839702fc157802306aa09dc182828905b2071c04781d70396075438c824120c240cc8278fc7209a16b429f899b27aa24243058e0f0f861f243e390532572216c46793012a8618f4ae486c10e76417422b833920b109060118355017e0abc182832106660a2416c81c703aa09bc12089e11476272c291881f10361f5c407951b0c1624040798866848309bc05f82af00460d54182828905b2071c047834103ae0754333830b1fe645cc8668df322b60aec0b685ad28620adc402873b0dc20902185c0f306163834462430b81e6182c04781cb03aa432c7ed90df007a1fdc0b785ad0a7e044418590db0f424b343d4885b105e2344707863d21a21cec22b90d706730d9c5e087bf0b9e279a137c0bf055e008c1aa830506420cc4199828905b2071c0ea8933128a24144988947119200143a3834f0c5609bc3d0881f06721f5c86590df044a15ec9d6471983aa1c6213bc1c703aa1a1c13b81670eca1c6638c90628ecb0754464860b1202432c7ed90df206600f429f890d0eca35a471f90db21ae115c8684901937e)))) (q (q (ReplayFast.packedGroup 6 0x1cbe00193fe8e43000cbe0466d8006384a27ac0031d510e06001838089e7000ca4a40ff800603fa278c003272513be00188f6893b000c9c143ff80064bea17fc00326910ade00182b68357000c96241a780064bfa0ccc0030e6d05ae00181aa8223000cbd5958481e314cc35940c1800624241d440b1807e00f481c408981e205a408940378a760de2001c0b1006e0ebc088837109ea13cca0886631d224ebc00185ff12c900de0588da3016200dc044816b1d7902260888371296d00de0cc8111006e0224060845927963af20ccc1110a9237620b5c1110112030422c95ed1dc6184c71c40b182d6504439787210112030408881a70762066423580b108b20bfc24e86b305b21a1c1ee803713ae0ffc181891a893b044404480c108b250441ee803709e613c4ae8845501da4e5c2a085451dfd0bfe0888089018202c422c941107ba00dc2778d3f1b6a217c020860b270212243488be11b160b4e2ff979c81635044058899f0bfe53e2058c0b1022105aea5c8111034e0ec40cc846b02d6000c01b82d31bd61a344bb42d38222069c1d8884c82d7000c04480c108b205ac17f8dd2834f069ca08866d000604441de82d31b9a0bfe088803704263b520d3c4f528220f742778cf883330444a0884ef09e60ec417f87710332321c1ee811107620dc40d3960f08ca000c24e8110834f000c08883b1034e12760b587a7257a20a455594b8834f000c39084ef09e61cbc3588eb70d1a337a0ccd411093a0f7408883b10332069c09d82d9006e02242798bdd05fa23f4624449d800652e4088853b093a0ec401b8aab272e5654414496f80ce51024b4c1e907b50bfe01b80890e4213bc279872f09ea2fcc6668c7d12d2194c35982d905fe23f462f496989e613d42778ccd006e2fcca088089034e0664668874501262a645bd81b7027613fc17e889918be20944b44771880a1dc408883b112f650440d384ef09e606644c48cdf190e024c550813b282201dc27784f305b20bf44b78c62931304441d8897b282201dc0d384f3033231c40498a8d02760b6417e886518a525ee01b84f317cd1dc601b84f313ae2f9a088c771022125b6346846b19651dc6a0884ef09ea0f6467c4111822239ba238d5691d6106869ea803f2ad104460889411006e022439084f30e5e13d40d083af0cc6397c3b88471090e12345f786b306060b6447e8bd28ee3571c18081a10ee2000c31dc3af1c15095e293851f0b3906860d081111d0a00dc27784f30c761a44724825705e623365f0848917b9095e0888e850c76504434680030342119427884f30d0e574422a80190042025427787fb0b424fb46ff8257119a30640f48bae919b12245d681e9182d18ee0d38199027604440d083ff006e0b644668bef060618ec5e648cd82220b640d083ff034e0664aa082fd189e18ee04488fc87ff00dc39084ef0e5e3264c038be0834350441ee800302223a1429c868d12da00dc31d88cd0ed227442f3941109de13d40498432822327a46aa8089018211644f48e691b2203d401e897b06ce00dc0d38199027604443d092cd1b92216c3e481cd0ec60684001816b04261f7a0d0c04d135e0224060845913d239a4a0884f52ab6397c1ff805f034125ee04c8e2092ef2674b7d49758f8a1da4adc49478a3e166a42fc4f309e24fa2426c0371f15184e2a2885e89cb18249d64471806e13bc27984f517ea0e1c5fc41a19c62187c6ff418584224a5a01bc037282102f601c82112b0100de05e8613006e1194aa294b8817b184c01b80bd2a8a119205ec1850c2600dc39084ef09e61cbc35880bd0ff60f642324185806e3b8c14e8dd8817b1c8401b872f0d6225d4ae38289030a213405e4185806e000c1098deb1bb21a340c28771076e36c20c2c0370c2625ec6ec8465134636c201bd5c70512022406084590dfa271c0c281a113d211c44a3800302d6374c6ec8dc9008a14ec1bc882910664af43c389b91b9a19b427280371a2111c623881851b81068604480c108ba061404480c10dfa571c238828903421dc400189471b811dc61d783bd138906866ec8185830a000c0d089e90ee20ebc4e283bd078234923b8c185000605ac0d082131376345c6aa8e7f0d421dc44bb41a1830a05ac00182130112030422c81a1131227a46aa8e691cde277428d934b1cfe397c35088d3137127760d0847113d238c404480c1030a000c4c4816b042614f424e89c700861bf41448d1b0d0e57fc2c64989811203041d7845d138906860c2800306e206841d793af077a26220d0c18502d626ec0014185938e010c04480c10dfa571c22c8471051213d4356854b128e117432e8e351c7227740c286030a925044aad95d103420ebcae549c78112030437e95c708e20a24a5c89471b0926de1de96f0935f0224060845d1cdd25de01c805304220212309c089018210e422c89b688e3571c4e3829104c6074c04480c113c2000c4bb845902d611c46e9861313be26bc68884e500a60f0c32187871066366422e8dc8935f373404480c108b2374c1b3849d09e613d46d886631b920ebc022853b06f220a43df89af1bc9277e1db89de93c3098c1448089018225dc37e86ad0a961974a0883dd2ba1271e13189e10512022406081a70332362ca5c89771af2116437e86ad0a96368c6ce845d0cba364409c80470a92098c27a955b2ba2) (q (ReplayFast.packedGroup 6 0x186c24c43d587aa604224ec1e70939447e2b6819888db06bc236511d80764c7208dc3650235145e07489c8887f145c21f4ce58e863392374c7430dd14456341963ca1ff06ecbb950ed974e2d3c0f48c08a1d3035c0b550dba0a60a448b34f4f8a8243ac7a74b0192262c0286ccefb18b54356232846709b21152869c0190e5d434662e84c915dd42c66cf8336a14f429c85882e914262dda858cb4f05d6316a853cb2f14262f3a83ec3f707f21494836c01f041141ae27184a908c94196192933112e516ee98185baa0bb0ee4905505996e6523c5a7504f820205aa814ceff2e51408662d863318b9407eafe949d26194076305810e99db009c0af8cec9ff32cbc5bc8b3d169605ec5bb4ff598f230d463d817b18292bae5758afe9b835ee450f4c1b8e7618cc34c412f825e120a580c2bb1b812bae5758b0102f62b8a5d8cbb103d2306a6f5cdeb08cd3ece25384649f1b262c093955b027d33ee67d81989ef715ec17f40c99d5a070403780c904113de671383b105653d9e18a82809ec70a241824f5f814a0fe27acc315054a1e9a509c2e705da2fba4e4d7251392284a7aac747069d3d462a08f4fae8216f27a6d6392b4111c601f84709e4b5a847924f3383ce081c24ec22d09393c96a2682ba9e0b159c6c54a27868e19ec5134d7b8556119a33dc67b1d0101c60388138992b17546bd44f989f2285458084c519293bfe5b58b6709922b024f7c15d13dd3ba606195669dc7119c23281750952138a766c1e91ca53a162628c749c932d7c7248ba897eb31c47428c7886af0d5c5fa8ec1808e3f8275ec0451f893ade33f85709d6345dc885821324293aa610b821d21a13a5610e8e91841e468a4aac9551fc13a268af821323893a162448c7496870d140b549099686242273fc64d2f1101c60388127075939be10c85572566506a735c0ff08c939a610996cc9cbf435479f4e4d8552346a724c1e91829390e137813a9c732d7c71acc4705c20c2460a4e3398f25c045af4e3197d6126c5e7410f86c6043a710cb4d291e2d9a709c54f070538365b996ed169d38265e796ed17d5381e74097bb1de937fe10382050a365642484c90917de0bb47604df798ea31ec57984c91be731d4a338c469bd7052c2324de58ac21a126ecd5330831374e50f82b3077e58da6e6cc4928a937260d18195027537162df81389b8316d4120445188a2138a5fbc4f526552f1e3a1869e973f2e7c5e38bf7102e2fea666c5450a925bdc8ac46d586361b546664dbf8c2a1dc42324b1f854a041a58bcb1f0992130c58b4db98e5a1c7c3594d118ac65eda0d3c3450332069c6884db58daa0c6a6d3c7251b4d12be29986b0862f0c5c25795aa9b6349d49434da78b6a31226d1c0fd1469367e36d963a9b3b1d644bb4d7b8ba600746bd4d9580060eb26c8ca0707f9362e00183aa9b0b044401380d69afb01bc1024d798e4a0c5416b4c7d8dee31f26aad11b21ee0a5481c4c17a232305c84b4393836e0e4a69fc49d041534961648198825748b40954d17a8b2138a688c6d5048133ee6e2867f048133e62648adc88bf326c22f4ce9a3c60a448514cdf9c460acc1de8a1faa22287cb3c914e922b245480e83b7204524561de89149937326c88e83b72249326e1de83b1226530deb048084983330dc60c8c9b02f63262668c41d276d333636c8240980f14946034cbdaa0650ba645d0c521460f047974c7d8df60662636d0130d1a405a62fc5670751312e62590a11e5a0ed48564c4b98960f041d98f2498973c8c1dd909a98931a0433e8240988b057425e4c3d8476023c2f085dd1857007499b4c298b66066260ec45d0d69305e14891d6980f14b43424c018d4a1aac0cc4bfda29644841d9912e97f33d0c8a583c122412fd6020835682274ef40894bf3a0565a648104bdd8ae209da5ebc56d2cdd2f4e5ad848916a52f4629982b69787106421943578a760d5a5e0c135026605aa5dac5cf02d52ebe9be959e975b06740d1810697331d3c5cac2770dfd2dee2e58d06886b5f0c21a4b2984de211256fc45b09012b3e052816a959318f425b47a1807a1ea43c893e08e2303d4972846b0e221e8235cc54700861ae2558d08f08ae424a550c289050502fe97380be94f7150c2a390c894f300fcafe4a6fafae123a51dc86f091d28e62d588d6919b23345f740f1803a03c251bc5ab25c51e26acf86c30f1128d627982828bef17dcb44477b8d5a0aac3bd4a338cb228c612d8304945f5cec1a849d593aa27ea516c09b034128ae99885f30fc11a6e01e869b2bf92336466848d09162fe2513c11108c5288e18187590d65287ea88829d052247f250bcfe1222a05bc81c4a158992130c57c4a0f82be056c0184a0b8d6619cc14149f1890e2f4a4f7c0a507f9275617081e913a927ae0ca93dc93d30d1c092816a81930704064816a93c70fbc36b98030831278626894f10e3a141a4eec1c52f05275e2a4966093a327d4126406f80de01ac0b549c784a208124e2c2911bdd26be08286252bd5268e29c92a2825354640948454933f15149e7499d8176172ca524989853a3e2a4bdc3fb07f216cc25d49778cee1ada4b2c3d3090924265a18b2917de0b8c5954003800624222b3c0030acd246e00197ae91ef000ca7b485f8006369a426c003303d1e9e0018e088ee3000cbd546158006185239bc0032eed) (ReplayFast.packedGroup 6 0x30440039470a9c70f2c77a5277a4ee3eea5e1c3cb1785434eb4d90d304fd31266248304a9bb0d1caac54dbabd6149caf854d996e22dbc59e8b4b1ce62cbaa6bc2c5062a0662a6ac34504fd532e03483d31cb552de19b8345296d531e850829123c10d661ac8760a9730a746254f7787663ddaa5bc16b0fd20662525ca4b149a05ec52f407580ea00c267ac82512d52d265b58b4916cd339e6738cf4a96b30fc0bd8cc2a95b1d5c25741298a4e1f8409454a9843e5bc2624cc49113d43a603782c721d15256916846485af0b0c16282d7033e05aa7a9c2131ea5520e7e082112345520610f82131ec14f4618281c527a14d2e20d934a9e37084c78d5471ac7208142b4806b083151be1d18ef480e301c41ef48c9819e2322075c65904b2039e07580e7060a4da44f4546d89122dbaa35d04f10bd51a62158138913f227c1824eb787463ada593c5cd0b962c9a9f3cdf527cd43e67ba9167042243e2a30c2111ec94aa620c843086334aa48c642d782d60c6497f412d825a0b5a8b7d16f0411105613f891b0502413c20a85e49727108c49c826097232e4c5c85451a8220982a26d7c925b20c12a19d1291f3608448c853b9a7720812a17c283024204e2a14cda3027150667a591570432438267dc7250e5a1cc467d410182020a0aa08c9391822001aa06cf0304423fb2158cc57176e2a441588ca4a6074c0c2de540996820b6c5ab524fac6a5bbc92783bb24d128ee938801f004228eaa03ccc1091632baa02c6c910214ffe0108d46a7fb05bc73d407584de01d29fdcc4928894fe6b15850aa7e70eac6c5801f02c94fbe1d283a727c31494af04bf397e64f8478983bd1e154f861df83c320453e167c28f8927c248429f4c02101ae413a9f3c40f02d54eae33a93aaa7c716b482e53e1876a48729eec0410b454f662d685a2a6074c0c1bc53d387e200c2673c4c719cd270e26489c2a797007c255538f84a658e2323c6470caa090223ec46508fa4e3a9e3d0b109c54ef65b98b4f15862dc426288fca0bb150cae181e49f0f2cbc5a58ac316f21ec45b94f859f0e41747c245bb8a8216ec1bc5395a72a2d3459682e916d102fe2a180bf252d1fbe053842b0fdd1c463048710a7774844b789112a70300849c053b788ba38029dad16b0bca044216ad7bb05a94ece8278282a7074dd49c14f9187863e429c1d38307bd4ebe0938ef52f6e082a9d5c7250ce62c029d3cb6916760b7c5964eed9dda29729d2c5631b154e565098c4f05d62f32784cf09202e087c7f04e79a2263e2c90842d5acb20e9473c856b05a924e62f18938a7273d0c1dd912ea71f1194233847b2dc9334666883dea70706642b38684a703007c0b2806e85430a84249537d8a761504921537b8a96166a9aecef526854d36827828694770594001463f905e1a3451d46398c7e143431c4c6d98da406a9a5d3b707bd4d2682882111e414d0e608964529b94cb620b932ba5b2304423f84810ada59127c3c3bf07623e1a993c67907214c762e69404a617158c2ce52ffa09e0a12769c283245a3b4a8f9d22d08c5477e23284a508cd31a6b5e835118d233c2259c4b308c5427e07980f523e53de68ef909e88e711cc7bc8291053a46aa97dd24b1b5a462a8efd1210522477a8fbd1f721720a448a446dd8d56185436e52f38f3a4d42973c3f91601497e8c591210426497a626cc4f0b023132932d2651bde4542971d25f1bde452a970d501171549c693883aa8f4305bc3d04215842608528fdd14d217a0a448fd52df861609325eecd6517b94b4610991a4a59f05747af52cdaac600c2962c5150b021f6446f8bc6a5670ccc27152a78a8e4a3a0c1c525270a060a36ec6dd18014a8e0d1824ca53b21d492e528185860c4c0b547e3aafa1f8c99d5275a3360792938d35b0acd498612685e32d6949760a4849ea4af05dc0ba816a8953119c25484649b4f1cb46d352538a364f1a928c2850bca1e9a827c0fd209d15c62ea85709d1b1c947465141967654dc5b44bfd99362ff2493c757124d438e33c86b0837b05640de4f79a1c643d25adcf79143d2d665ad8b58837b13640de4735a3a21cd287ed095222e0a448ea503fa07e450414a90fca44716c41fb521f9656523c5984be388ca119c6c684a52c192d0eb58861b0203040407e8b4305012cce5f78b33165a16045f14b338b0a2cca8b9d1732dfe2dd42bf8b76895312a422a521b82de38fa614c3fd0b6316c461444bf897e14f4aff51e78e4234fa8eec45108c9475e14e92cea3a3474490a83b1243d47461db83bd2415466e023919a96b716145ad8c6a96b32d6c5ac51cf88165634a9851cb8eae1ac28e1c195083147063ab8432a37b1a04a21519f8a4a14742ce4ebd80823af28cdc03f00863f3222fcdef08bd4616392871b0d61043e2d6810ea2f337bc64d49478a4e251a58ecdeb05fd2b36942925d076649c24c7c98f163a1614566517396be31e42c08c7696b7160c2bf8b5aa2e32c2c2c08b0ca2df4d6c24e516b88ce11942688454a2bb160454a514f8e82260a8a1c841007a3fa289fcf8b24bd41c68d4829120e142d689f91ef052242d222fc37108bd2c5e27b8b16931b0a544c6513b8772568a408c4c51021257e092895e9b4706946d14089807a022289cc54310253d9e3a593fa9c7f010471f49f38a5a27ca311c6231ecd278e2ed89e28933))) (q (ReplayFast.packedGroup 6 0x28a42d68bae889b3f04796829d1e8d0206074944703824da44f4808706aa0c14aa381390246549416c825d04a20814949808128fe1d3c1928a07085a100407c854d2d121a9c0888c7d08c503e60e09547288e4da44f48fb10e9e1a1c09c81212a4a0974320918508aa5e2478284c101f258fc09489c9089a160c2cc83b90da63f04aaa8f46889b2fec2438bfe81f303645ed96371c46389c224808ba97a57d2040c1c102720484a23936913d25494aa38087066e1e8c23180810a3e15349d99185011502060e0952526d2511c4f4813902420cdc3d183070246094410286872a8e09741c18017003602049d98e751b3e0c6c36a93c707fa461427b8b930ae6158c07c8a1f0eca2b740d88b2f069a20844618bdb173e1d2c9928f67173903e694980d901f21254439878717b61126b1b852f1c4d03e694980d92f6a2cbc07c83b9089244b487d912b1fca1a7481e4449842245a482a87eb232d03e636997ad2aaa3ebc78b8a2d1f8502061c1801b25261a1c12e80d90a4e180c2968257075652b42718497010203e485489c9089a4e4c93b829d243d0206814939f12b628a47ab85ad013208dc3f288610f0a0204005805500a611248c940f981f216641dc8fc11e5a518c7a340f9876e0f0c7cf80f91e191e8e9168d9f1b6a115234ec0fb0d35166693e926f215a2394899444da5064a2485d88e52295039e5bb848b16dd03268a8820f2339021e04380e90279022e0cd89da810f117404590ff010e153cab5408b81d2022c22e97c305f6194c35683030f460b6422d81c10272048c19b82512a420814049c9931eb64ef2045c2ab0f46153c32e844d010e11740e0808b276e55aca0b408b84ba153c92985990cba14c4a5f8d1b05b218a41b881c104b20c146248347024a032409c819d00ee022c07388cd0ff621dc8ff869d1912160c2c08c9f01264f6c57f487789f22c64646848b19c22c4c66c40e790ee13e458c80e7128247e4648950081cf039c58b469d8ff61a742c083c890ef16848fb8b3325091e8e32681c10cb20964182812512411a7664b8cdd091633c21e4c5831931039e2bf83c90d39024e649848719b5021e22e809326d250ac22e80e701264da422d808726425484155854f10ee1972043c2ab01ce11742138993010e024c9b4954704ba1e8c18193c924a603247ad8b728f47039c22e84271326021c049944703824da44f483050d5a271c5b94651a2a6430c1489200810f024c9b4845d2856039c043845d08b62e04a9087a30ca221da3d1c4f701264da4aa394eb0f452e06073808709ee024c16c845d0c52264c6c283030d5a271c5b88b4f17022de24e3d44703824da44f481390246271c7ad4d8589ee264c04993692a8e1e8e155809304ba494c9e480c91eb62dda075c9932a420cda073c0930c9a03aa043c2ab0a9e116c22e83af01261e8c04384890d0e13dc9b481c12a4a551c12e865d24a64c84a158993279203247ad8b6e810f1a1c27b944703824da44f4813902421264aa3825d01b2039c17e865d24a64f2499080c9139250ac4c991f7010d039e155868701cd1e8e343809301d5021e85c8fb52292427c3d18086911717a4b2e44a78346041c46442b18bf228d2094cb2b28ce2cc2081c1112cda115207fc0ff0ea2281c192825b08ca107415882530bfe17e4a6e8dbf020657148c2888b08aa009c2a892e682070c1488a8455004e008408180d713d204d41ef81290ad60eb207fc25b0562129c15885ff04b6537430085f91b7e094c232841d1b0a571486a81bb004e008406b80fe9b0b119c26c94dd1b7e11941828f4f03760f4c0468ef51b0a4352253c5ff29ba17e4300846708ca109427184a7033240b4871922d216140b618282c521613d3e0dd9815288e01c4735852721a93346a858bee8e7f16b49ee47038e7e1402094c3df0fc23344094870285630cc412985ff05e64ee4180841d084a096c23384c108ca0a242f382d9075e54bc19982a520f65c847a7925f21b223f45db902d05613d3e7c58f4f22b2441c3099048aaaf0244018552f88964aca227c0411e0104be013844f025d04ae77a812aaa3b14ec1b943938cca0e4a4cac99507f9535672988ed151528d6a6a8a349e83178c21948ef91de3d02816c1e9183d3c468168f11043e3faa97acd9f058a4bd2924c36106c64922a75d4eb19914dce046890ca23f2a442448a8ca0af132454b4f2785561ab49e44c438d82310a06ec1b52a3a03722b4c2070ad24d6c88f4591979e23f45f54533a0ae084479340f18a661adc2c880f0975b09345d689d0a39f0f7409e50658a7a58cc2c64f5999f659fa4c8c9912a5d3ade1e991ce96431c6c59045df8bbe3ada4bbc75712ed339e066824c925b0864496438d86ce0e3265ec33320c92c863938f5896370b6465e4b1999ce2c6c59084c3163133be04c954b26e608d2673cce7099213146774d95a6d20f7ca928d9498d733c4a478c6aaa930244046803099f71c7467d554188660f4420c4a3f836e28faa9dc71d2d9d54de92092350d1a48f2535c2ed05ca29aaa9ac3d902793ec6827827e9eaf012407c8fb11e82084c7ab552fad46330a854d04321763ca40c390a8aa2f5a44577551188665436003826082ab05540534bd391fa2f4aa85cbeb09122f9aa7bcf031e020a7478b4d179a2e0cdaa73c06711e52f0e5e18436a8e3) (q (ReplayFast.packedGroup 6 0x4c225c9c03f2aee51ea5c7d54b293a204a5c5d74503c10326b9e973f01912e2677786950d22455a16bc2d702012e06916952129d113961b384e496b30f4c21b40ff84ba03fa599c3d3082d2cc697f8285004e286a58ec5070eb610c2056c0ad2c212c66ab590fe81ef0bdc07b47f788e225aa089c60b01e6044a3eec7dd04510316062825d01d21fdc2a683d70b392c5e58b8749171d2c5e5c48743171508de2d6823688830104220948a9627466c75e414d829a4daa57ec659140d2b062b183d11a9d1c66268844b0e32141c3929668945b0664162891a812b006401080949437018c06b49f1874612124e3c3bf07623e924d2c2c9040d25b60378bd692c7258c1db83c31f5121de34e88771e8d25a61bf804a92c749f41dc8fc092bb160c67b49538896264a4a8c3b9078649b24a0c7132afd24862a68382921f52e492748ef994a090c5db4877877244ca439c67711f1218637f939917b91a162ab81fa8c3b11ec2b5861d0d090f26a338bce80ff0f2403f8e20902f048409d470b8e161a62167c2cf237a51523fdc551095d1fbe2a1942d0d411e3eb1b8e23043e0864b1794188f17159c1d54787877e0ef47a3477b9d0254641d6476d8a861a9a0cfd3a1178d055620680a502aa067a224c449164914e604d83ec80ff2d641e4807e8a67263c5608aff0b022bf2298c9512412456414890c8828333340a0452b96564e3459844b59e5e087c824444996da2cf440b8b6e885b18d496041c1814a0fea0aac4b507f903e6025842a80470924692400181d203e40de81c12a4a000412e804b00464d8ca23813d2a8e0484092877b21aa14c44a3890d087e5b7c0aa402381f20cc407c813d000243fc9b184e106aa049409184dd0982551c9b481bd038254940b3825d060a112419182511afa008c20f93751e9e365429286dc804704f409283050d0e0b64090954726d2511c949804b085a14ac01187ef121a5b7c1f986dd0a72256c9cf8a291c7e14ccb85452b824638dc1d5852b08551d965f88cf917d503e607480f9027906865b381a119311bce107918c81f303a407c44ad895a3d7a369cdf315e63a1463945f79e760f0c89245e596ee38342ccd46d16e514ce87c89bf2865145e20b824d12725aa2085d1df08a903e607c8301288e09640e082510272049409181212a8e5494000804b04ba0ccc15584671bd6145c3b091dd20f614cc9c1810b0855145e233825d0846134428185168a674da4aa3952502721d8483d8f05004610aa07cd447038204e40928259060a551c9b482511afa097400081212a4a4a4c29989730c9a1d3c07c8a07083e04442f284548a67070409c82590002112409093692a4a012c19b8e751b3e243c21183f7122610aa07cc1c102720484a2395472a4a000412e947f064a25cc326874f085a281c200811108aa03e428f85f68a2f4ed42324449827204944f9942e887f1ab458e4023804626944b1895312ba121c7ca43a7a47a42540b7901681930324b9e400181d20002056c6632a6219fc9b64087aa42286a041c6952581000609e80e9000207040419547288e4da482789e9054a0c8c13f40838002059c16c808703820364a239369027243fc4f486f30246130422b8355074e0ebc1eb83cb252609441988205060a1a1c0418a290a2e256c04c80ad0f1e1e2c437876d092a112447e8bce874f0704000944706aa43fc2708457098204e409193690de627a4a929547037a059c16c808704ba0364216840125260c8c12883311bfe0c1429c85331452145c4ad939f01325e542d680ad0f221f2c21f84270b320e9c2c18be0887f58dc71187ad078610fc4fb903e8a6709742a695cd26b614ca29cc129143e58dcb9497b507864e94711452f8a7214ba353c63522aa14fc8ab46358a7a14e429b91588b332f6447e8bfe884f23f421345338a9a5a2417f442793e22f321e4c3c9291e109a238c57f1aa1109e5ac8c4c879306841e48c6a834316142c08c96810332944b48bb680ff523c9704001800203a40e0813901020ccc15283010512048ca23936913d25494043825d04a2081403f83d72f3901fe94980d912b628a49cf89c9013216b403f83cb084e068429b847128321a34a758f5b08ae23bc4b68d69207901fe4ad929301b201fc1d3c1a1074e27dc20097951cbe14ccb9191ee83430684a0c9133220a4374823853f0c69000607481c101020ccc17e83012a4a0b64000842716e641645e9946d29d5000604081c101d204e4091944726d227a41288205054a0bf418082892a4a0b64043825d2f3a097406c807f00020e9c5c987fb20b10006949859922aa43c48999157220a43747a385ad03a20d8c2ae853f0c1600043dc45998b321f2c0008fbf1e5a3dfcb918f1280ff09748b940018f521e1403f8055000242b234ed39307860edc79e463581e64072040c355010116660f196f9254d14be346863481030204074944703824da44f48305084e1a1c043813902460b6406c8251040a4a4c1e583d7266e461429786df0e9e5e246d184c108ae020c9cf895b1452166471185908b3314dca4f443fac6e389c2248219043e0d8c2aa878121ae10fc9d640838252287cb1b8e231c4e561c041818708d6451a297c0e9288e07049b489e9010e02041eb92930272048c1288205084e0484a9282d901b20cdc18387a308c61304b90939f12b6) (ReplayFast.packedGroup 6 0x14a22cdc59b0b163cc410f904a8b17412c51190c70bfa019c8318069215e179c62182130a7a162c45787cd28f63f622fec85f215e17f41ec885f215e27342fe4a7b83765e0a42fc3d304ba217c47990a490bf217c063904a90bf288c863904b04264e3c83145fda096429451190c70766179c023853d2192353c981459b8bfe431a227c59b04a6113a2cdd0c90bfe41cc7ec80992096150c1aa9639215e288c798859b04c2153406c90a5076a4472227cdb3049241cc22783070bfa432411d8a231e62412c7ec8a7b26a64cec3f28bcd1062374c1bb90a4889f113c864459ba09629ec5118f310072510401096390aca081c6d9859b0b3a4d7417c826107ae10fc06c9441003e3494419841f0f263f64b4f95fd216d113e8398fd914463cc4aa187e50bfe20c485f8bcd214a15041df844e8bfb0b0430f94ef0042217c35785fd2735353e2d690729a4b0ebc1bc90a49a37087cacd4c6780ce4bc2632cf311446431a631c04925e1310e1db90be9447288caa290a4944717fca7c83dd04ae03a404a83711446262c8b584369447412c8648fd9217e03a41e997ed214a310c86385ff1c16556c6948401216e57eca99884f14461f9c619826098870ef4b788ded042620a483192bf2f76389420095fb216d30ce11d933b20e530be1e589f725d242da606c0552b0638425f0d28d206205bc86345179db64542036c417127201b428b45dd8bba2f825a0c7550d652a061d796f08e470004130466d9c5a3bc2215d20f2426116490c42738d8a09cca6040cd86d60c0468d81bb2b6e0c8c3558335019a10ac9b1866d187a4a8a336c36b094f0004c05442b800256f44898091011a173c0dd890106d60c0419195b72ac20344000891308b2129cadf40cdaac2079c116842b01224e141ff80d12a7a27d49ad8453019910ae60890ff08ba0f7a068c1bb1226024404681331769033648981a3288e034406694e12aad0dae0008913037604ec09e80911a361ad431481270346066c3919371295656dc1918331066a0cac731842b1a9e13041f081e70cda1ce43ab84d907920daca338a81069e207c5a088052d492d0662188a295030b9c16d8b4086d70dac6328c0d185e2d5c63182dd1ce50dae1b58a8118ce30cc0db86c92b690dae62a86bf28ee0daa1e4c3c917d5346e000891303763494356813d2b6e1aa468d8595065609840c180f09a4b34949b1813d0b7e0c0c0008261127233e47314d259a3606ecadb93ed1a4a36e41958d4f80023942692c0011226024404685cf037604ccade816a9a370f74a234cf9800256fa4ccc99916e53386986809b2abd33767548eb089e751848af42d789e60b5a66dc03f2b3d32362d69313260d2b3e01f84bf842612fa018c1d5209e00c496692fe8063075482782cb159e00c2626c20b0a4e4d32624d54502792ffeaa28466934b1c9438e849d134900ae3ac82f900552b063a382ed2bbd2a1e1298ba6950b02e4496c745091a01f495d476ba6e252ac8f3440795122a142448a86879b014c496425185e64e1211ec563079a1672062c0c522ea442411e820f0422084c8ec8f83240e03a42ff83dd23fa4824b2195450a86421c13091e5008608ec1288bff06f220a495c8c492011094688480c522ea08f4109920704223e0c1ee85ff041e47640748c972c8634a4a28955a847b44249048543047a0364804964d235508f6884823d23ca5bc412891eb076247f2128c2510f864afc8049109047a479402387cb0f221f1c98092090a865bc41d792e923e2102c8d5876b086108fe2008430847b402488492090a8609443e393010f961e443e192bf257a00fc11e8f8307b25514974920723e227dc8f59087047e05bcaa591aa847f03148ba920308ae47f48fa83b7137108f68d58e41221209443e192bf158200fc3e587910f8e4c04904854325d247c44fb91eb210e4a940629175041a0d8c02992b92a86552cb2686c3047a08fc6268147035e03bc2034c4d818a45d495e8dad077247f2560d10907960f5c8f58c8d240d094688490090d424822039c073158103161288f83018a4022128cc4d04a2481c12993ed07ba325e9d885a0818b0944062920684a344241288f83043e14f462691ab04761eb43e19209257216b446e823523e20024acc83c1077647944fb91ea84a348246268251235608ec88491fd192e539c8f29009077a37b4666d2eb2675325e8849087008646ac80483af221214f499d87e510620de41ec91e492eb14f410f87ad077625d2626d109189a481c29e81d5000258e48f58c8d1f06019ca21953d0a3614946e682f7210e482413091fd0086179c1db91ab0b5a4c0c8f28c9387b223ca648c53d12ea592a646c53d1913087cace4c6b861e53344764c4da01225bc7c180c5a21200e49048c4d2c7203148f591d904361a843e58785227647f2626d109241200e462691ab0fca4ae404c879110621f0c05786a10bfe01f46f691e5179b0f5c5e640c5818a55442b282f7040d03162df91092412150c0ea8251288258e48f591fd0772031404c91aa818b008400f801501b2447406291e4989b08ec624d33b23552ffe8f583b70762481caa291e497f72fec7e08f9b077a3eea5fdcbfb077e0f049444bfba4d20f0c931444f86f20ddc2274be18d9a16d25eec7470d312f4e8748d7c979b15344ec4baf89d613a46564b9f9626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c1874e9f8a7e446a74bce232c6e061c7134cdd8582188a4aace7512a91bce7588cdd0de53a16742820f043a468273ace75041e08747fd4e85a2aa085c86f4e759fda085c7ed4e2d9f8e3f141098fd6801b003471642c7801a0b1a710c00d1c412f060068bc0989b003462640d1801a0342018c00d00612f4e0068bd28ed700343b54b31801a2cc2516c00d14591e2e006878a85af003416b4e6b801a4a02011c00d0045397e0068fb09ca30034a6b443f801a10fa081c00d020515a600685689c8300348694e3d801a51aa20ac00d0829379e00693e69477003451d4de1801a4fca6efc00d24e11b7600686dc9b97003497f4dbb801a4e02614c00d185136ce0068e6a9b5300348274d8b801a495a2d8c00d0b6135d600692229ae300348f34d6d801a3dea6a6c00d1e0931f60068c7c9a7f00346c54c5f801a317a69dc00d1a7d30060068c0097a300345e8406f801a01ba088c00d0221030600680c0800700340014567801a159a48dc00d12351e9e00687a68ee300343b84615801a185239bc00d0e6d1cbe006872e9a6b00346a64d2b801a4ada27ac00d09e913c600684f089df003427742ff801a0bfa15bc00d056d06ae00681aa833300340cc416b801a05aa687d4f108965cc25fbc98316d92ed61458297210641dc1d9907897630a2c14b908296d30a642274b2d801a494401393e8958300345fb86f51e4d2506b18857f128127166608c1f296a2faa4dac1af0362195e0008a768c93192432b82408fa700340dd8bb48f6b2de459e8b4b02f62cba34dc125108919b60e287d28b17434462b455f8eb630ca259c40b27dd0d26006804907b255cc722872f0a3a153c1fe8df509650d1e217896d08310d160b7858a86870004bf6423d8a8256c446e41738a9a08f2012c4c70d7e05240d88823103a1ed442188bb004a05cca1a84a126fe03d434d422d8b0a2b020d2cb892922444a0cbc3d70abd00462ec8f40801b553c008954700920d140088e13032e0d1c0d2822d06863bdc1098011069234d4000844f079e56f40068e9f0bce2cb21a4c3431dee1eb43e58785045a084c116805306863bdc2278db3001906961a38d3b032e0d0c1a4866d138a34ac01c8ef1252e1f244678343034a3b9437389b51c7a55c423141a580220d0c22b81a51b5119b61a18011045a073c6d483cf11ca231474b8ec30f860d8c2ae866d2ae21efc3058e3c86930d1c69d8343045a155c10980012b4e56f400682890bce1a34ad243479a1e0d0c6ef8de7032e0d14008822d068e0d241e7800d2a9a372c34683b717622da2687cde71a1e0d0c6ef822d043235d400683c3115934ee1a1853d2af527161a1822d0426084469541a58aa63b0a0cbc011034a065c024813886cb0d9404d8d6c868b00441ec954680230d0c69d8da9002234ec1a18ddf2c8e3bdc1a289c51c7934ee0088d3b00820004ade800d0bce0ef46b88de11c6e36ea6b8c3bd137608b21a2c345068e35c20f8c1f1077a4d3a71bc5ad19110d0e1a183490bfe1c8a716c19d02b20442710c4f50d6d384612689392e6936fe6f683790a76445a53eca7d20a122b60298db30d1a22b26d9c3c30c8522b64568db29b6b4f7c0864db38432268a6d1c42f01fe10ca5c8d33b2aba1f925b5cb9116d536560d895d29afb2a4c8ae8a52879f01a41e792f0858f0b1c6be4d85a4e61fb2400d33910024a6a4d3c743134d35a61a3868309dd1c2e380870a84f7149c13d820a86bf4bdc71f835f2b3d35660248c669aa34e6447c4d4f8aaa0edc2c64d25854a536a1bbc0990a820d842d6816d02d200d49828c8906ee447439e882901b64ae499d85cd0be2231c0c780ef00a21b0a649c05507720e62590c2a92bed25b62fc84368aa71f2c021829d0aa517f62a185fc8ea7150498647318e6225b2097c019025d134e3a984d293e303a4649406b80d6356233fc67f13e12c4e1b88b12819f033cbc6472b8e562c8251fc36524910e3e0dc8001147d0e361c7838c98d34a446344c9192264b7a644c541260531967f096f12015310e268977089a71b3c2694c33838a13442834b2d876e3242492d14116590ea624184810ad60ea216ac2d51de924060dd89008f3f03843cf8924985f193c2ca86b48de71bcc8924bcd979a1d2c3a08cc6979b316439e8c5c946f096cb934a23853a49a24e6c71b13b5162e01e852986f220cc3d58441001e0432227ca370b16429482596f10a52431c511844f1e6114a651b904b0b164294b788529043a42644e68b9386aa1c8a4e6c58b214a28dc4e690c90a823f641bc8829257230ca51bd0bf0b1642941df83bd18c927362c590a5008e412a227c2110436418c22790988fdf0f04a54458b8b160f5c3f748afa64219aa3f7c7ef2096162c2a68a231e6214a44ec906304222d7a3f7c58b0a9a14a43f7930b215d1fbe2c58a231e620ee485f458b9fb2162c798904b007e431c29e83d921921fbc35087c30f961f1c95f8791260230bc85790bf076e2d7a42fc0e908611fbe2c58f3107b203a43f745fd81361a842fe8a368fdf162c798904b218e084ca7390628bfb16ac5c984c70fdd166e29e884f257e1f344588d810b064c322c5d0c9218e162c7ec40838442020a2c5d04b0a6e00d43d687c30f961f1c95f87912602162c61790ae8b1714dc6444529a0e643242d6859b209643242c58f310bce) (ReplayFast.packedGroup 6 0x16f263fc4e909d6139cbff8cae90db13b4afd884b256a110c95f88b110de213c3e687930b5614fc38a8181031a1c1c27584e710da37444628a7927aa1a8495885bd1b4229be31994a5091d21b627695fb10962214bf18ddb09da57ec42787cd118a36923ddc4ed09d6596a1f4c09b09da13a41f443d187a23b721f4d7cd1cb10f461e88e7d00e60fa474e886d1a62220c779854d0f75220e27584e7076e29ba436c3e91d3a1f3e27684eb09ce0ee402a8e1d072d0fa61e88e7d13ee0fa475947bb87a255cc73e43e981360f4473e807309da13a41f4884b256a22142218ec91b5e396422b8eea87a3061c039854500823b7431f88fb1de63acc1e88e9d1a520e946988ec9077e5fa21e8c07309d6139c1d894390f750e9627684e91a52158c2058d31074a0efc2258c7e830f0f440c38e7d00823ad474e8edd075e01cc31f87bb1de620a41ee92bd1dc1061e03983cb07ae0f6474e8ef31dba34c434681871bc50f461d7807309d6139c1e883cb07ae0f6468e8d371bae1a34247886910da4af4441956d2fc61f3a6ebc4ed09d63a646968055072e20e44378f049a6f13b42758d371072375c7418e989baf13ac273868d2ada123cbfc8e8a9a6f13ac27392b510de110c247868d1d8934767478ed71a4655b441e87cd0f5a375a3e7c4571d250f461d784ed09d63abc1ee83d10f9e39b468a8e5d00aa0e5c41c886f1df91f3e75783d100e614fc1d784e909ce010475083d52fea20bc44287cf1d0e3b1cbf1841b1d26129465b47cf875e01041ea882d260220a495e80730a7e5fd47508eaf07ba13b42758397072a34dc004850f1a3a110498287cf02ce1b7c6938ec708364aaa757c0730a7e0ebc27684e909d6139c7868e7700823a8475a83d52fea3a64414882d1d5e4af498083950a1e1f3c77384a51d8e106c65b4f0d875e01cc78680411d6a0f5431f97ef10513c3603983af09d6139c7868d1507a639745378e6c9e1b01cc78687ad1b8d3c361d796049e0b3b5c77ec4eb09ce124277ccddb1ba3115c6e84ef79bd20f52770cd371a613b1e27684e909d65fdc6504eb59d420ebc03985452fea010427684e907a21eec763882f1de63abc44297e308163ad47734ec780e61514bfa804109da13a43dd863f105e3b7475388852fc6102c7688eb5894a328a750c3af00e60104bf48ec907aa20a495e8ea11d160f44762863f1d753a861d7956d1a6e3b141ee8d1e9d070e5c02a8d2c94df1a34537956c90d713ac273868d077a123c435951c9abb35741cb463f89d6139c31f4e5989d2139cbe84e1789d2139c68e97fb1a4d23ee47d97d29bd34c5cab6463f877a18fc3dd4ddd8f9a2222498c757126101ce0398efc9ae710bc70a850318bd1d4eafd92af0ea501ce0398de891a701041eac54106f101ce1ea88d31d0601cc75083b51d8e34da039cd7311a63a0c1ea85431bba5bc4bfa8211043e3ad470b80731df137761ea88d31d060efc7704d3789da13ac02a83b5072d234e6b983d509da13ac4698ef907ae153469b8ea100aa37743e192bd072e0ee47704ddd87aa1a841088ddd1c2d34de4698ef902e717fc0b948d387aa13b43d687c3257a4afcafa95fb1d4227dc75a43d59a6e03a469b88d31d06396477c83dd0bfe382c64d84310eae034cbe181c51dee532c20983d52a66049cbc28c7d2b5a52da77bc3dd1c1613ac750898b1dee31c272ccd371ae6234c741818d0e0e13ac78286a11a82084c10e82891c2e39641aa844f1dde0a44bc980c5151a4cfc0954f058f9620c46f683bd1dc1234e6b9803f0a8655141ec8ef91e0a3ad44fb8ea111a6539c70b48d38aaa13b4275821300be4a5c1cec8d307393c16aa28ef907b235cc27695fb109e1f34a7386a10426385a77bc3b11dc13bc6428887508121c342504eef89d231542758c5309ce315c71ac1c5024e27826c2cd8511d9348616e8c08868f0d1c00083dd01a6348264dc3dd086d0d1e777825b1dde0d1c000816705b20cc4a4c86f312aa429c64d80971c8a0ebc2204c9b85b21bcc489974507222ca471a953319360ec41de820f23292ca60488b289ddf00041958260868f0f6400097ed2ad623cc0dd80d30a3a018c2789299068d2b0679386f915813b96284824905fd034e06984dd2f860cc4195891311a2023404889009db7005400f9372941b0934c054a0392d65a2c70148f78086580a38fc1b52ec1034e26e80d28a0f426c1db90a089bf244c00a801f1651034e50181bb01a606740bc40d381a6119c76d8133037600042838bc102a623dc16c871d0e725f0cb358e0100ee137cc0d95f7113e079c8b9871f141a08a45bb8b4f14a62de45ba8f55036a205440f871311b6306a506c7d90fae208446f88c1069e316c6238c5d18b25e9460d471f89be00045978bcf14ce2fc411497391419034e76d81bb0002012426e92f914062c7438f81331dca3bbc069834908313bbe6318eda9dcb244c20980690fa53b6e26e90fe9d873e544e3cec3077a271a761cec307720edc7cb4ec39f2249324b2c12712ca4cca501c4dd125509a620d83d107a601c20f7c8211186207c40287d700fa160c3a585ed2f2617c411582290a86062405a87130b4e076415e8a0304d207ba75ec629273108b60da822c9d6306643678d749aab01bc69d49339aaa24cc2278ea985220312499c29312653a7e2a18e9e861f)) (q (ReplayFast.packedGroup 6 0x1cc2a583af0b3a17fc039854b13b237f42d085631cba1eec41e87cd00e61ab47238dc7041e1a82060c0c11cf903ee38d8d0e81830304738837b09d2139c07d8885099a05bc6c740fb81060ebc1bd84ed0f92212cafd8e611b8e1a841098dfd1cda38941db8e5c818339f404183af06f6030412e80fb054e345472283e7081a5a7a1f3c25d075e3914255812b1cba01cc1f38e77076e39b21f3c54b0bf606ac27a859e854f0a9c2ff8e768257102c0348d7281f7179c2768e612bf616ac95f88b10bfe39dc29b85bc8183020c1bd812b018234541d7885e81830ebc6e382a71cee030407d8e60818312b470a842f1cda141428183b909ea030472e42a7878639b2095c08306f613b409580d9054e39840748d15006a5e52153c40b1cba39b41dc80e91a2904ae04183af06f601cc276843709a211646c78baf1cce5f3c42e88492bf634c473040fb89da57ec95f88b1109e1f343c987150302063438385430d4229e4a52930c81070dec041812b054e03ec1f3841f091f13a427384d9196d107e04182a70256107c1cf83e706f603ec7318c7f0901107e1f384ed09ce32921f3c37b010604ac15380fb09da13a420d8159194503ee6c784ed09d203ec20d8b03194605bc2688e7081f713b427484e701f6334c736844b2fba399a07dc0730c521c3c2748181031a1c1c273841f073e39745488cb7161205bc73886fd1986112c37680fb0f2d0a9e09582a709da13ac20d8ca082b313540ac81bf02f104ae0418d8f06f604ac1f38e7102de2bca1f3c3e7088713a42688c7287cf139c63a412b89d2139c09584dd09b2323a095c4e9025606fc0bc815918e504ae27484e72dae323a041c07309da13a427584e70a9e020c09584c10886123c1f38c8f1902321c4f6861702b219ac19c81790746470a1f3c4c11cc601cc1e583e6891f020c73184ed09d213ac0df817902b2123c1e5841b280654a4665448f80e613a42758c8508b64fd497c444381061304731807309d213ac4fb8443037e05e499e815908362b7c6424443810627dc2608e6300e60f9e56f82a789d6139c657412b80e61174041816706f6369401e80730a9e55cc693812b1d5627dc74983e7107a1e4caa58e2882575f4c9638db6810701cc2a7837b2ae6134c1e583d70256117422d80831a16346468f97d90885020e04180fb1d1e5f7474540fb87ce1f3c41c97df1d75020e01a80730a9e13a427584e71b42364c6d58da51b360f9c73280fb107214343018d8310de2214041848f099e362434386df054e1972095c37b09a601cc22e80730a9e55cc1bd83cb00e613b427484eb09ce116c31f8d0b1b3636846c980fb0eea360c07682a9164204aca908cd90836332a269c0730a9e55cc27484eb08ba0e0c22d80190036134c31f8d0b1b36368407d8d830552186c59082832a424b6464240fb89da13a407d95db0eea21746c9884913ee5f4c6cb463f82de3b44bee8ebe89a701cc22e854f09da13a427584e715ea2bec57b8af91ba20e8c4fb8ac8888755b41f38d2c86f734f41bd84431ad50dee1bd8d63105e21bc2698d5309d6139c1de849088870dec6b1882f10de13ac273844309210dee2698d53008a0dec6b7444389a6354c02283bf076234142218d56806f0ef401b44d380e613b422e845b1ace357cbe7885d1092134c6ad961f1add134e0398d630a9e27dcab98d050f9e355a221cd291ab6061c6b74397876637a4555414d9c2a140c0cc4073829a35bc1cb80730886357c22b8d631ace5f2c6ad89f71aae220c3e78d6b2a8a3412221c14d1a7a01ccbf38d4287cf13b427597c687a313b427584e707621244434886f257a20bc6ae4397829a01cc6b78d531a7a01140c38d5b1ac618fc6b583971a0a34a46ab8d43076226221cbc4eb09ce4a541df9438830f0f9c976837a829b01cc0c383d10a7e053402097e1261223ec41788852fc60e5c7528ebf09ce3aec4358ec50bfe110c2688c75086e0efc0748d1e888713b42748c7319460ec42058e8a872f053403983d10a7e23ec0c383970886365c27484a51d8e31cc2058d9307623682221c0410a7e4c2441788852fc636921cbc07307a20534020853f261220bc44297e310661f344628ddb00e60f440c3814d008214fc98488330f9a231447d8a6f1b9d0536221814d07a201cc22b83971b4a5f8c44288b52b9235fa1cbc07307a221b40a6844308ae134c21c88631df223143e192bd1da227dc74984ed09d6220c77395451a4e01541dc839690c70f4403997e3111222143e688b5118a57246de44d39b9e3aac6cb97e31bba2312221c86d00e6134c752844310c61f346cb88c51b9d134e0a684eb09ce27dc69b84d31baf584465744d393ee134c6e8d4fb0e3a1c62269c4d3030e0f4403984ed09d632842758421084631c454687150302063438384eb196a32c437384d1294a3afc6ed97e50d4134de5d789f72c2134c620596109a3b112c65a414d90da39841e8818700e6371c01f853f1a3a399c221886310ba1f9c3c987cd26024f5414982991c8e0d547778e1f1026550c0a6954a9a3b29bc73897e3110a22d4ae48e1e94df1c542748181031a1c1c27384a51d8e32dc639842308422a3c65c94a516e121b603983d10a7e1c542768181031a1c1c27584e70b5657ec427884b257e1e4c3e6886f116221b47368dc714f24f5435092b114de) (q (ReplayFast.packedGroup 6 0x2b9412782e515aa20040f487d50a291c560e1812706064d5c7c68d9c8c7f2b0c31f82d905da2c3451084fc8c7f0004520808d00ee18ec581839f275e000452081b50c762c0c31f835110461e7443e871192722b5232cc4251612049c09e813926d20b640e18aef11fa10941d08127126a1304a4489930942196432686471ad20c12387cb0d0e8e000452081b506a2208c42b8385073e2c0ca2d85ed84a62b52250c75101fe0df45ca42d5800229042508421084a2c0c57982d50c7601f456142d585b20b8c16a8ae48943277458581c50e8e0004520812705b225ac40f88231042236c42188c30e1e106cb628af32de615fcbb487130e1a17b434c8ad501aa34ac2ad89e102862c3c58386e7094210e4995824c8e1f000452082d9038a049c5818fa70c7513f60008a41161619dc4c5838503de07143888ad50e1e173405c8b0308621c5420441ef93160e140008a41024e24dc38c8b0326ae2bcc27e82d906020bec4b58ac315ba07bc57244fd89fa2264412871f800229043a5976689fb00045208b090cee4f5ca3284fd13251c663a58e0310b22094bb3471193160e1433b800114822c2c1a581c50e222c0c2188e030e2b259442c82d919e91c463ab81c50cee049c2f180d52b5a156ca5b470f88362bcc58580010e1e2902376c41b15e62c2c0008a410dda1c3e56a8a0515851bb658586ed0e0f5e8c57246ed800229044b5881f100a2c14a89864b83ce24e22bdc677126a10843aa8b09033223f4a3289930af65d4a31fc74b0e9a2c2c2108b088c7706d405d898326a2053c3828795161a2144a50898a8c2f2c242128af28bf70abc49c81e71822544c4c58b048853064421443cf88ba0f3c74a85f6879f3ce402483cf12aa00fc22b861714fa17ec472917c8c2f5d14107821d0532465482f8711233117ee1098457245e239453e45f7a9a64912286d16504264752276c21721c113ae0e181251a9113a610c88ac89cf1a34021829d0d72524c3e48511119e0e220fec55d03f90c464468893101e1e6ca91831089ab16c41f98757085d134e4898c94899f194c18086b4899b1d1c38f44bb8cb2368a25bc5f9033112ce1de83c31ea5127624e83bf077a3efa24ed26707863e62247c7870bed120639286770f15110e7f18fcd0522400a211c0630831107e5fa9407090e1234659441186c20d8c925440d8f92144c97e43e98d7e0e92117c0430d721f2c3d487c310b60a7411792d5098e4b7219cca410577415c5484285881e286a0ebc29716d103f60008cbd0df2186c154832505021bd42a781d7030e0b3451682bb050a03f409d81c3032a324413041d78a9e186c15d81d70672156c21942bb8c360aa4192828505024cc42a796530dfa075c15d818700320e0c01381d7083a25ec6d343d18a9613d42ce4209893a08221bbd29f2f1d0c2e00193cc811f08ec047830a856f19dc15b407380e60dda1d4c07311150e960399386874701cc961439780e654e20c7c073031d0dee039877c854f01cc452426980e622820c6c0731139061e37c86f50331061637e8e6283034fb46e2406f80de082a0acc1250fa503ee4cd8c568183087c79040838a961854120403980720612039c37b010601cc0ac8da12f9e4ad44178e0f1db901ce060818700e603ec22c80831b363aec3e783970762347c76283dd0301030606080fb07461414281808306e2102c2568e150006159c1348c5e830f056474741818746110c07d415981f60e8c268818101f703ec6d080831b5e15040ac83d11b250566060840b02b103ee1d181590842108c07d415981060dc4763846081f703ec1d180c10862102ca9580fb030e0e8c7008eef09d62ebc6588159054e2c1207dc0c1074613b4275841b1d8e03ec6504187830e0dec041804109d2139c7758edd1de60fa4b978036830f030404184e909ce3bac76e83e9099a2204442885b105e5f3c4138ec907620e9474e40c186f6061c0c697d3257e20a404189d7018235da0c6c18701060dec27484e71d56365c0b784cd110a20bc4eb8dce830f0e8c268818703030e8c041871509da13a40c0818d0e0e328c210841b0846110c65c8a8f077a0efc9f5418786f6020c0208ea7030e3b721d1c41f09da139c65284eb195e27fc1d4840d098201cc314870f0e0e123c240841107461164a2c92d9187e307c26b8cc30dda23a4407830f04ca2fac32d864b048218f42da4481881a01cc22c8480891f139c2768ca5081a129420584808907000421b448189ce13ac6eb447f8002290a1d4c4e707522c22206cc7f01060dc423042a786f61c540b78e93054e341a1f4c37b1b5e05bc77543a989d2139c24796d7196d03ee27684e90752102c65187190e3a03ea1d4c47f2a761202153c37b010601041d98ef68183376c1f48dce81070dec04180c1054e1034039845d08b60ea4259940302b2398c38e8483175d12ce1d780730a9e1174ab5845b096624ec9b644b389d612cc773950f1b5512ce1d783c3076e342c68c84b31c2d1036039854f075e1174ab58da11a463b4476b83e907763a9c4fb8e8e875313ac2738caf018201cc2a78083075e0e0c00d801508ba116c206872519f6107c25d84b703360fbc1d4441f89d2139c65b440d818201cc22d936c87cf153cab5813c854f01cc0609545054e1ab409e42a78c76020a060c08306f6030473b8e7d0bfe) (ReplayFast.packedGroup 6 0x16b4aa187bf060e09c4301828720e9030606085ff0c21030684a82d5018118462a689d92a8a4d221afc35f0bf7247c79045db875e0f5c1e590951a36422a1afc3af1f9602c481c83d907a60f741af909721125c4c84590951b7e079c1b08555105220cc4168f8b25721e4c9809067260e4bdc71f93ad2676567c2f486c5028e09b4635457b9062275a21ac5ff0b4227642ce90510ac6422c6d68401086907be42395f4826340e47c5804712260dc41e3856512de08ec833823d03de42349bd86a90261148e6f7852183de419a27ec9b9211d0f1e124971086bf0f6484483af207229f4b7842d5a12e09661ec909504b2356453e4259a07255cc2a7844f01620f6429b8d810f861f2c3e392bf0f224c04122d2e9211a091484840398a8600e2122c5730c521ad434689f721160edca9a8c7883df113c81c9089008e24cc13189d7106620b43c9930122721b9c1af8fca82631a8c2d880828077010401d80471e0503c60b4818e805707bc0158aef01e22c24122948e8057096c01540f183de00ac12e8a41158603c40988b050cca1094579858500fa08b4577825515aa09645818387078d0966210802a83df00ac0988b0501e2122c244861680572b0c1228131160a03c43438b0b22e207bc245848915e62c24000855b14822c3c0158aef1f3a106c58141ef81e21a1c5619171161609140988b050cca2f1c47088e311be225441288c30e3e2bbc0f78a410f9e2c24387879683df2c2c12280f102622c143328687158645c45e388e3104a1c7c0f7424584b20914572425981e20b945614245848a13ac57742458eea03c2098c13115de1864078824515e6096458481312bca2bba12cc0f102620b5457741318f7603c43c3824515e603c40988b09036e25043be8b0a8263072412c8ae50d0604c412280f105ee537c3cb933304aa3d3212cc24515e603c40008a4104b213f45778ac304aa1614290807d05ca2b5458481e9084208a458187d526725ea227ec24515e603c416a82e32bca2c2212cc24501e2199c5798b0b0f2e15fc57782d505c6585458442458c7e049c38c81c3027107be12c8aee81e303c416c857b1616091427b8b0d00020bec180830315862b9456e8aef112e07bc40f8b05100a111c27e85fb15a903c6122857b161613dc5868ac301e22bbc0f78b050bb6148c572867105c2225c40f881b100a4ce4a89931903ce1c42291cb0d048a03c45778ac30002290429182e715ba4f142608d453012194c5ff4523961a0c242ed857b1616091427b80f115de00045208935252221fc47e852309822bcc61794f5161e264c3718ad5040207fc45793650122057227ec57b16162c0c2e58245148206dc08e867105c2225c40a84fd103e086493945db800209142bd84f7086503c6127857b161603c458185cb161a184438a8b0503861d645618001048a1d2456a832d06520c745878add15da2cb436093b115ca07a416e89e681e318445868759158609142bd8b0b000229040db874909ee24d41278ad528e60cb49eb8993185e03c42ed86d707de16d2308cac3048a000452081b70af62c2c3a4865915e515ee12d857a8bdb517c9a8457b8bda2bcc2bd8aef04ba2904122825315862b5403e86108bdb17b420e8b028af717b45818aef0af6148c20e8af28a47091458684870a462c122bdc5ed1606175c5778245161a0b6420e8af3090e15ec58245ed84ba29041228aef161a2b0c31d8af30b2e1bb403b87072522206c99c813d05f62b94bd485ec8e0f0b6417097970cf22b92376cb0d0176091443282d905ce351456e463b81761d3403e930f10ca121c30c8b04848b2c341228b0889fb2904585874b13062c0a122c1c5048a2c2c27e8aef005651fc58744fd848a2b0c27e863b16061c1c376463b848a13f45828b0b0e96000452081b5158610042e584310c762b9417096bd102a260c40f821910a518ee17d892307ba249a122cac300022904212842115e62c0c03e824515aa095457789fb0f2a1e6c42888210c761c1e17087068c77000452081b501760d4431d870528162c12122c421160610945798ac3048a096c57742458ba20004520807d13aa1d9c1228ae48f9f1224bc7470f88363394581402b80562c342f3879708362c0c5618ce50ebe00ac586938909820ca456e8633117e22ec9b786bf0f9d00ae5618329063a2b745768e010d821304387936f0c5200ac57284d105ba2c1c739978516091c3e561873d11e2230c4138af30b061c3a413c8f1118623a418e8aed0ebe1cf420d8b030b964ab41cb85730cbe0c0c35b47cf89a22c1a3ddc25914811966bbc86588f2f1e1c5798b0b0002093c5208ad501725da4bb188c103ce236c0fa8b052af22b94bc38ac28f0f0ca44cb8adc8efb06dc12a8ac3150a2b52387d3250cb3093c56a461985b20d2c31f8af30a462c3416a8b09091a5bb2291c913024e19dcbe484fd0eaa1acc1c886190a4634442c985d309de5e0c0cc81c50c7a2c244c994668c7f2bbc31f8aef0e1e2c3432c84fc8e1f2bbc387877585da2b0a387c7470d0e000452081b506a2208c42b8775070a0e7c3878b031c062c2a3bac747000229040da83511046225440f88db05aa2c24093961129be246432c8b0b27ae13044c987750ae60f7c22d93988eeb197c75e86988e33096c046871907a64eba38ccb0b0e2a2c3456180772af2)))) (q (q (ReplayFast.packedGroup 6 0x487415c855523664844977837910524ae41b0891f1f124d9c11e93ad060e08ec30182610652072473c8b3104da474a15cc059056e484415c854125de0de4416930110561da441492bd06c2247c7c48e4f244a0d7c21883dd07a646cc91b921d03a216b440985550bd617a43df82a70b1a0db41d283930eae1d7c6be898318b50e9648f8f8900ce5d221c9d237123e5d240f3876b07b635f45dd8983049e316a1b6d237115236b4654804d05aa45fa1afc91f1f120784200840b083648746d6917f13b2019c91b917305ab1d5c3b542b98a824bbc1bc882d26024c1c8d942b7923e3e240f0957280b3247c7c48c9b247248dc5ac921d0aaa0784ab992110a7610cc20084110e6a444c73c93bb1bda25c4414882b105a019c95e8769260222a41ca8059056e17ac2c082b915223304bc9876b0eb2315a15ccded105a4c0441881cd246e14eca4782b9227246ca15cd2370bd217ac48f8f8900ce0a240f08e4f0dbe16dc3dc86030d7a19a4317818d2476223432e978f0ed61d6453b42b7952632fc2c383930a150a9e33086bd0c561cec0c69526829b106c0a642878e8e1a7c4718825142100a60148f5f07f25cdca59816a837b0714a92401b803631220cbc74f140d05ce3a3874119ed006e1eb801b1c15043e30580f3021d006e0b986af00360f5c2a683830bfe065c8cf859d05fe006439581bd06020d5400b83371b3e0ff4000950d086106f697c8323086e06f49ad401b87ae15341c1801b002a0a1c2b18e5b1a8e0adc2cf428787ae272c1eb854d0706006c00b82a71c161d3c17f8287140e1b341fe42a787ae00047d0896c850f35b41b6877f28fe470c2184039853a075c01c42718cca08b212cce6b1b9509160cc83150f4d08fe6398af3098e31ea117c4f50ace0f7a044ceed14d60222106c7910f5205bc6da41318572113a095cdbb041503262c388ab092903060db879e816302e407093f1292d022652e8a7f05c229ca02ec7fd260d015e02b8fe100ae55141ec805b00ba1174060845700721ae42a9901080bb017402d805707b203a4a73954512aa4054808822f2aea00e202ec05b00ae551422d8039053a406446287c9119e40543738c6d0c71015e02d83d900ba116c01c80b1053a151c22b80e929ce551409588c50f861f2c3e487c5254a1ea446787690112340c0b7816d074e39548c080c92a6e48d42ab83890fd618e42c48edf0c0e181437285e9074a0a9c02b880b057a07ea095c29d007a490c4bf923f0fbe05bc4d640b180ba115c50b892b00550176aba805c81375ac4286405d88c655cc1ec805d007203a4a73954500b6078435a809b222248bc060868d16ed026e35a957303c20f6429f83670c12239488b81a5219e31e45048557076e44344fb92c9221e10042d5948d2bf501761ec80e929ce551402d92312aea00e488c897f0aa61ae201cc91f1f1e00e402d92412a8a0f6407494e70bee446c0219247203646ec0b79764807300e41d783d707b20f2c9228f8f2236016c91d922100aa087c3218781257a3a8c04d403980b6446c01c9247123e3e3c22b92330182406cab981e12236491429e80430d421f0c3e587c7257a4afc3c8930101624ba402e40c19ab20f3a058d245076e11ac2aa839b009a27c204dc457246500e602d84572466491c07a83672a8a3e3c80d854d2236010c0e68e9f0bfe27648c38053007238643e187cb0ec61ea4054810c80bb48ac4fb922080b7425c81c809b1f96425429b805b00ba422412c803f1e421eb42ed87c30f961f1c22e92bf0f224c04122844e8137016c02e908909820f5c2a6954508ba17fc7e589d9207202c47908ab1089e424430890510a8e51ec3e187cb0f8e4af495f87912602425c974908d13ee422c1dc89b880bb425c7e5891f01360104060909500b63c8484680d921160ecc1ea88330f2620a495e92b90aaa15046c39039137604ac1cc800900b2017422080af035e03843ca837b028e550c833412ba0ce0f6c99d40d987a604aa04dcf2101d2030484a805b098216ac04d908b07a640e406c95fb08025eec3318a7d13ba37e446b40d980824afc2cd882907a9026e04d80410a820ecc1ea8441105220cc95f879307da57ecafe8149080a3b62060c5ff0bf603041b8974d2072152c29140c1a12240e4a7c898b211603a41ee809506e2016c1d894d11f1620a495c92bd01821d64290813107a241440a584fc8183098411d933b20cd016e1af820d00b6247c79080c11c15016e02d90892072425406c87ef1e41036606c908b00b642241af9039047e425c0749095041a424c7e5835f207242342fe8437086229f4a3897a322e508fe7128a7d018d083606c908b00b6422481c80c70bfe4e3c53e40d980b6422406c83b1212103661af8fcb00b6422448f8f2101d240e484b80951bda3e2c41482890a424ae406c90950aaa419caa18783060e09b4afb907481b3016c84490391bda20a495e835f0a9610d2060c0e92f86326a02dcfcb06be40e48499097018217f484689f72116016c2f385ff212a0b544ba8f2080b7425c81c8fcb21260d7c06085fd211a27dc84586a10f864af4106909505aa3c8402d95f501b208fa106d09720723f2c849835f018217f484689f721160d8c35087c3254a4af42a181cd0a9a2764490954520a20064790820d0aba5b34138944f19264242138c2af2572) (q (ReplayFast.packedGroup 6 0x2640a2933a8c331cd430c8f848fdf24fc88c47eb852e0a2c842421b84363c223efc0950e5e39140b247cfaa8210da060c5cd017203023ddcf431f723dac78747b9984e0b846304431800210c23cfc79f0f2e185c09e479fa39e1e5e2ff8ac08f0f1d6c9c4478397ba5764ae9477f836a06c452247418b961d023bec5cb265e50f23bacf2305223dd23b1c5cd0e831d0c2f84721982258a4390471fa662227a38cc12726ad1c06380870d0be11c5689e90452e56454a388c2ab030e0cda387cfb320d641eca2b46a9a89200aa041c0830d52504a383c24713d201ba37ccdfb26ca34fa1dac3b51eee3dfa1dac3b5078247a2376c32113b51b8e1998ee28daf0f7430c44118822246a366c1b1098a352a313c6730c4d0bbe1778d412a5a4282208c27f0822397a35cd3ed0ed51abe167953c879f155c2aa919682630f3c0988617251d04c635c915924d61abc94583cf04260ef410e91a5248e019c97880190262349406246b98d5e45641e780492a8a4bc4947806725a11abe94586af2a8a4a3c35c83b7068649fa35cc3cf16bd1abe1e7861722b249ac94589b7251d185e2ff8618879f45641ee83cf07b249aa1e7d28f0c2e491c48983af0262031435783cf2349185e16c83dd251e185c35a86b3843a2dda357c3af13750a662a18f5c8437503410e821b1e2508861108219057d0a3e16086231dc9082e499820b05320a3a356d48328311a8ea9e82cd059d1a7e176858112ce0d44389980e8cd310e4be446619fe6401c1098fde8cb3034c62b464392ba327a096cda7025918fe2199733086d022e04595c08c77244c76d463981660932317d787049e2e6a30ec0d30905186614285a08c2f540c58d80588bb317644e84611874235a47ac864706fa03fa304c1b712590a161ee82b881cb0394142400d83220032163c543260d066e0cd82c689bb19d47104261962613720dfc1bf04c1065e3268196825f03f472640e981d25e02016c02d025d104612e8410806300c408041d183a2323207cc13301f1040e3b881028bf70d8c60645f786e22e7a1d4c5eb0751176e1a58c688bab3a144bf41558b620552167c125059d174e4b192768b1b123c5fc42cd946a0b34122428f851e0a6c81b44ed8bee163410e84ec8b3f016c2cf821d042e40ca2cfd047041e417a105c44f018a0a3449941d583aa149c105852d0c3637322cec2532a79166e1aa90168b1b3a448ab458992260d7c18d4571976a2ff22b3c6290e7a159a21dc0b706c90e3621d838c8acf15cc1d4865f0d6115862e285f087cf04f41f3855393e201949c843e784b6154c12e83e7027a015c1ec972729ce59642f24553827a006c2fc855304ba0f9c1ec957313e210bca738e450a3a2e2c0328069083e24641fe455d87b255cc4f8842f1c8a14742a78d9100d1154e12e97ed02790f9ea9a83e68a9b546c61643e780360f9c35a448189021ac2282d11f1529000e205842f095a385428285030006317a0f8c53b03e1152e48a902682e70d4ca1281728a7b1bd437c8d3b0046082216dcb2f169e0b6c59e4523915e34ca15cc5ff01d20ae43ab8436857303a429185ff233e3914619843107fa14f432786ad2d125d3415c453d8a4603a461985ff233e39141fe84310a7a36e43598dc91bb114f607485ff0a465e8c619919f1c8a0ff4218830328a1148e2ff80e9086d148633a858f0ae113f63aa91c0807700ec9e18f3b006a3f8a0d4cb1309ba4a4c1ec81a91626137401984fd16261374aa2929289fb384c35a41a99626137494983d9035113d64208043228506a694980e909ea06a421844f59626137494995730c9e00cc2a5891325260254464853d03522c4c26e954505f60c042319573086e146c28f850523965fc49c281012a6613d427e85210a46450c1db846b18e1152e07492928a7b2c4c26e92930352115c1ec80e906935f0c21b41a99626137494995450692174c0d4891318550d2694982fb1626137418081a9270a1d5412e85e72a8a00cc34383d9012a4bc4bf68a35026a55cc1a4853500d210bc27b97c308ae13d427e91430a420edc064c5550191148e820803d1fcd1486823803d1fd913f67f2803d207913d6021803f10823f1c7e88fc91fae277c7e744e9836a0d34411879d26a221f45ce41a984ba17541ec954529ce5fb40d444dda3363f8c01e903a886b17642ea85d720da5a7a211c1b507d910462ec85d72cd91016746946487db1d04c098238879f0b041e743dbaaea1ad21eac13507a300041a44251a70a094417d8bee879f023409a8205048e2f041af8c4c87671cb430e841880d301a421143a7878613a21d2c3c313450e4e092953e86db070c2758dc916850d7e0468091141d0ade1c788d515e1098626e94e483c3019c4f84059923e3e2407481e1246e17fc02c41e1923e3e2407491b3222615cc29e8261202648e42d69113007e247c7c4930711ae22c44b892b900ce4cec4f8823b242258e40f042618bce01620f0c7351911016613083af03c2247c7c4843100b20adcc0281c52e9a16742d08e452ee215843ab819909560ae66e48418856f078448f8f89075e55ac90892ef080248dc39a840b244a48e4889859b2bf6404a130c2b72422016413082b90a92444a15cc40125de0de441492bd257e0d7c912958f2365098615b921100b2247c7c4843107ba0f4c91c937d246e) (ReplayFast.packedGroup 6 0xc7e0f38a2e84ff143c644407381321504039844084bb2d9c5a68eff28cd09562f3871522450616198827f0d3613a40c2890904aa0cbc18f86af068e3fe20c2c4df011a097448980910b9e09fc0dd82db0eaa165c20e83232f2e1dac09d86b50cbe50ac0c2825309820d1c5b68a5316f22c945b98b4b0e1206dca3a85d1072e2232274c1bb09d224243aa8323082113a63ae831f0821137e13f83310722096c853427f89be0234048825d1226240426085cf075e06ec191825b07ce0cc40b382db00ee372459489e9012e009c13f864f0eaa165c20e82530ed65c8431384e88c9f0cc40dd832309be244c04680910b9e37244f48059066a24042608a7b04b60b6c86c88fd1389189e105879f2932255422086f289bf06ec16d83910852372426f45239982148c548459d9986545454b4553836e52c49a842e58f720b941768c0a88eb313c23a8c988a472efc0a744df9a56107c02c43dbacca05bc56643918bfe0f6c29182db0eaa09744b6842f1226179c1c88a1d0d6a4dc426e86792a66372420c85530646137c0dd8e3d0ed6133c00e84d90b4a16742ea86f327ba25522cecb5f165e15c4a6c452385b61d549b884dd0d6a287412e842f122610a404a864f0a45154e2a984a526e21d5426e86b51226154c4f1801c8aa7261c27142db8aa60714a42825b084a198c2ff86272e4e167471c825b2e4e1ad45fe870f0ca60b6a2cec1c5085237244f4859c8e1f1bcc107821d232a0ec44d54637a31e499c8f186372145198e2a986270bfe1cd4129825d084a108412d80770cc631e45418c470e8e053c4c180b91755198e2a986270e6a0974212842104b601dc4938641950631bc6238ba91c9217443b34627884a071421097830cc515765ab95b516a913f638784e2825f153c09744af949e519c52d43ab882e0eac2b5944488eb512457f44378aaa155c8c44349a83e4d42158c2831da64ffa140c00108650406000810101920d22080c28106060c0408080c907ae0f649b482b1230a5e2487f89da85630004064828107960f5c1ec84a7086e262c35586a5019a18a418182d902024ec4be1891306fe10cca888c3d121a16c496b8c01019e079c35d899308ea330ca3382b088eb228c15844378d4a5d42140c281027a18ec4f84281800204ec09e806511e5094631186fe8203032444095b70202065418091f2832b04f4aa286b4820356dc3298b42807300e402d40c98192065444040c984a2080c42d83010192006c17d800112260a040808b430a5a147c3209337095e55cca5684e310fe13f409c843706fe0fc4b71428185020944101885b0602032417d922d2f920c0c16c84c1000206b40e28433064a129c49c81e7056223f41a6881f100a10b660f9513195d0ac60158c571812314c62e87af29d90a06128885b0602032400d82fb06060a04320833684a3216c18080c905f606ec19188811cbd080e101845d00364614064875510b60c0499b8a2d060e00846b889f10242179c48b885b00360c0c16c84c12e424e7c4ad8a290eda026423a823684071d54064885b05f60c0415840c990b6217422e82030eaa006c064855d05f61a1c0d4842d1c4658dc31a8a1f0786189c39b82508c4f1bdc3aa82fb0c4d1cde1e5886916bd1576000855b0ab910b642d830101920c0c260855b0791032642d830108ba080c3aa801b0606130434386b1035219d4064842507960f6421683c88c4f094c799442d9c4618d49e382511d5a4d8a064c85b06021174101875500361ac433a918508ae189cbcc85e706060b64343842d09ee034c210855f0e6e276c1298f5f26d22c0429a886b1c46287c6e080c91c4d21ae03b8547800213a653384e9179d10b642d845d0406006c3aa9799085e032c2178401230a0bec181830109821a1c9e381bb1b1605d46a68133024610b41e442519c46389cb1b878f2581080e42d886d07aa511c436845710b6006c8c2885d0002244c9b48251032606ec0e28107086e10cc4358547009a080c42d82fb003646143a78f330476000421b843308020ebc180830310da27dc26086870792388c2988e2708e63a5c2aa8399038e20f43f3933a84070004219843710da006c8c284570c4e27dc42d891309c60df44f182410406129a2a3cd710e9e138c1bf93d284a3216c180830305f6006c09c812300021a1c43689f704a210cc200842d11050a662a38298910713041e4442d9c46287c2988e272c6e18d4afa883d257a1f9c4538d4f0f1e087c10281c71c5611ca128c85b05f6006c8c2936910da27dc343875704a235547118e272c6e06a43c7842c90db216c17d801b230a2174000887f038a1d5c440888326d221b2441c3d906864aa2440c001033a511c1ec80490e5d21fe0008bc3086e0f64a234251838a51fc128486d9aaa2832128c01b239619d4069885b06020c0c8c2885d13b61a1c0ce936904a221ae12684a690d30d0c608878e90c716ac670905d10bf38b4148866090bb006c22e933690b7312460e4853828e063a425cc092dda307a424ccb5281e32b2423c4c11992503c65d484185862d0a41cc1550381000e1d780031d8511560cb845512e51f763ee85f0904f125c5c689c3098a2b42412cfef043e40ba25ac4b52189204e47e8cc28aff15fc2c18b768d3b1a7443b914a831716b40c5480b820a4cc491689f51cd51ff61e183cc828b))) (q (ReplayFast.packedGroup 6 0xa9412c40fb8dbe03ea0c0c54327aa1034a184121866204841ee818126be0c120c0c12101a606ec17d8597094e060449c82808243035c3cb81bb0b42040412b86d726c6605409090d482a70ebc24141378c3a035e19880d70222096c46840e58b0a5b5206bc15302ea2f04088825b01ae272cae89545012a0394198830481cb034c21780d5026e4354191911481af054c26c8111066228c4191815302ea2f0406b80d5222a175c19a80d3037613c463194990e5e00cc6b080950982096c2f382d902ce244c072841307622ff430087a722de5c841e4841f052236c443191ec81af06ec0a9817509e235845e0825301ad04460a98175037604445e0872f04a6032c45a411182a613642ff8153066a0c8c10181110d4a4d8c2fc804b01f21b7426a826e8223054c1018755037660542329447266e04420abc601096d054e0dd894901a643fc0a9834302ad09565df817e82af10bc1e895e282a7034c0ab85ff037605e41c7875504a643fcb6b82fb066a15a4198892102a6096c16c81670bf210bc20082a104aa1b743fd42a1adae034c4a2859084ab1694a4c81a90eaa1a1c2f38d3308d219dc2d88255133208342fb85a3105247ec95f82a1077a42d4add902e841b52649fb972d0c7a16f410688b684ab52642f3897504aa1944b9093dd00ba3a221c7c4410e3a0cc412d88d1060a5b5c0ab8253222a02546998d59071d1106198825b060a055c129911511a2025419a81bb12925b5c6998d59071e1cb4162867d0882289a1c7c89f0e3e2c8423141578376055c0bc437786ee53ca15bc8d5071e11fc15b48a186b60b3612482cc80df4e149b2806e8beb17d47ff420184021c8a050c0a12f1d0dae1b587ef830a04f22c7c7590b1d04de17981368e171c2c9bf434996ea0d244528acb158a2afc4fc942286931fbc5ae875d16fe0d24a1347ef8fde22845a88b570176132440147efa84e51244118b7d25e61fba4bfca1921c925de862821320c125d68028fd505223faa4b9c2490e4511fe0da847e8047008c69d49719e56346c8554913827e28c206fc9132a91000600080de89bf000426f45238002148a2cec0010b3919060008640895f0004257477f80021dfa3efc0010fbd1f3e00087ce8107244c041412d922604b2324c9130c911846489861080eb244c03a463f800218fa4b7c00129a91fee48987fa8a0b000428242b780020ada4b6c0012cd90d7e489835e8577000415d44bb800212ea250c91309412186489886082b3244c0ac496592262ca23e9c9130fa50046000801092bf00046be495d8002368a4a0c913141d24064898900927f000458e44078002101a49dc00117a502560008094926f000459849358002286a07cc91301f124ce4898b9882070004081433980020ce2498c913188924b60008a4a924700045e1492180023902464c9131191246e48994688113000404446479226191a36ac9130da9245648993fa9223244c967490d922635b2484c9131b4d23ee48989ee91e7244c72141a79226069a478c91317a11916489864491d3244c48648099226202246ac00111a9238e0008910803b244c00e466b922619aa310c9130c410576489815c8e5f0004397477780021dda470c9131eb122d6000969c84ef244c13b426f922609ba06bc00101ad22be0008a64915b000452b48ab80022922453c00114a522960008a3c91430004527489d80022932120c913048122660008a62912f0004530488b80022952444c001153d22160008a989107000454e488180022a6a43fc001155d21b60008a5090d70004536486980022a0a42ec0011545216e0008aac90a70004545482780022a42412c00115291fbe0008a5a8fd7000454647b9800229c23d7c00115111d9e0008a668ebb000452f4737800229d238ac001156d1c3e0008a448da7000452346cb80022aca34dc001156919e60008aa48cc70004553465d800229a2329c00114b1193e0008aa88357312c14881aa82a332dc0a88c3e8c7b33a489341cb83963422313c2ab297d17d6ac7900e8b9f209c5c389c31709164e885829d2431163e3cf86b68a0f0cf44294347868e24c2261cc170fd61fba23ad505097910ce1528cdc8763599428383b1077a42b21dac00122d610ca1d4c3a9111a2412193c751083a3ac2174c2e705d22dda06fc50521b206d41a688230f3a50fc9ce80de83570ed48f091db07763dd209fc25b188e000454181ab0ab606ac09f82f305f631e463d8bdb0c6606d43ad93890abe13041f68c72835706ac63a425d98de453c63d413f835604fc2108c74826f049409b413f824a10bc0e282db027d06ae0d5825d0bfe270212ec25d11fa13040d5834b0002244c23a83271e4a1d4427b81990d9e1b4a193c751064e17e40cc86cb024a4d8c04a895f29ce061c233447584ba523c27b8683083d09761a582d91c6617fc99341ab8356049412e82d9026f061409b425d835631ec47e84c309825b5c63941ab835631eca2484f7069638cc23a88fd291e122450a94c515ed06ae63d81ab142a519a0d5c5cf05b231eca2484f71226163c12e86790355163eb6b84c128cd09761a5825d05c22b8a0d5c7550d6e2d042c9858f0bea18f40d545cf98f613dc1a588fd0982173cb6b8df68b9f23f42618c7289d3156c21744df9eaa0d340da8a888883153c32e43478f3e25da197c8251e29) (q (ReplayFast.packedGroup 6 0x165c20e8c510cae315c0db8ba70116394c3f687f1100a1e7442b935128b601dc1c283df13160f9c62982d905f6544c604408b83ce0c24876405598ba40849ed8c54806b195c62b80a11d72029462d4013850202840458c5b0e32314c62b865718b21d240db80550a0222444028035174e004c18082fb179e302408e80ce80270284009813c81170154050801318b2195c62b81b7169e1604b64819e80ab02840098035174e315c62c87490cae06dc04590d9024e60540158281073e0154b088007123213fc21c83e118aa4a74446408b850202840098035174e315c62c87490cae06dc38c8c5330122f3c0838c09023a022c27f8891100a033a045c0a10026130404541078142004c17d813c819f2d3c33882dd0c960afa060c4e121fd02862418c470cae02840a98c5d18ae06dc067802b29da224c3cd8b4f00fa030407040cf814204443f740a198ae195c6238c5b169e028430440c181722a1a052c65718ae06dc38184fb18ba130413340a181722e9c1298482806b31642e686570172315c3a481b7139e274c01a966301424c744068377111a51cc29b84832672203c1d780c0806b31642e68657017208ec62b8749036e273c4e9803500ee0a0424183af014a015427f92cb1e3e17bc44694730a6e4ce440780c1a6b223b42ab805301090296c0a813d094e436201ac03518b2195c62b81b7123a34042608c51014a120c045d0ff00ab315c2c589a9032e4364093839f123100d61c28055006a0a0202ac65713a6273c62b8c5900aa0e140dd80cf018215cc1db8c470026605404540cf83760e1403b83b9027a605462381210117436408083de80ab02e43a481b72cc6028498e880d06ee2234a3980550a6e15541dd9339101e02149ac40358802195c05c8c5718b21d240db80cf2cc60284406837728e600d404540cf8906316462b8657019e1a1c08384c104ce162a083c5cd01721d240db84ff10064b2c78f85ef28e638ea067c483075e00ac32b80b90682315c62c8749036e273c4e98c5b21b2049c31f8919181231544d497871d9e052440192cb111a0dec01a80550152046421e40858b5a026401a8085087a1e0495c87bf04e608da052c48300272d3c04883af18ae31643a480770cae06dc4e789d3014a10a406780df12ca09bc076802b02b613fc9508803123a223405580a9016e02ec407877300261f9445b8833109e05840ee8c5502be135c62e94fd020e0dd4131951b07b230b4118832104fa46b46908bce83bb06dc3a484ff1126230c4468875102250dc38686c70e0217bc2be85c082c30d94add85c70bdd057e22981070b865484131854d18b9056e1d38c56814b02440468c5900ee315c32b8133056a04cc09a8c5718b21d2403b8657036e273c4e9802b014a03b41e483eb178234d40ad8c55135230b476792a11006247436480ab015202dc7658310814b02940488c5918ae037c0af8bc111920a020afc02b00ee195c0b0815f18aa26a46168803123a1b2405d8ba703ba314449c800708724cac59940a598b2315c32b83e106160fac06f80a501462f021f5c02b026604d462b8c590e9201dc1e48bc11a6a056c62a940518590f2662b86570166067440183a78982162ca2e89a8861704cc048808d00ee0ad63e980b31006064e2608264819f37245a78c5900ee195c62b81b705020f4c067819303760c2c0038419174e0ad44a78c08861700ac3a483e107e2315440886bf0d9231741928c2c819f0f4c1ec82811b9210a45a786d718b201dc32b8c57036e27a46958c09129e2e9c2f1800719ce033c1f083f3270a3154293856d132a0c2c86c846106d6533c271430b8cae06dc02c96632e4e22341b594cf10ea00aca1b8c5c84d71d1432b891f261d099e4048e7e833f1de4b318713033d0996495894901a243fa128c4ef0c8d074e7f68ff11f8a3c0c1d38fda82e30c2c1ef41538666038e2ad83eb02a6038c19a8af1157e01f40cb82fb135205c4064840d075e17fc241417195c22b64326874f27321bfc12886b10da210541328ae881c7065c0a98335056e0fac17d82d90c9a0f240718b3916562d54262817116a621ccbe485730bfe10e45ba94c30e1a07720b8c4c5090e13ec4488805064a338c5a340e382a6315403e83c90e9e054c1d78335056e0fac17d82d90c9a131420993990dfe359412886b10d761b444868573082a038c5ec817103ba19a421340e383a6052426280e30156099c60189a1181e09ac5a2891d120a200c18880b70289099e0e980ab098a09941338c31168a33fc3a488030876204220ac3a51ef9104e1f581530792131437b8415082617fc17f85c51e3e316220ac57308270324206c64d266e21cc37b83af0e9e1fec2da8003012a35845f143c998ae054e0a98335056e0fac16c834d103e201417d864d0bfe23e44399399081a13046578b73183e0f246718447064a094c5d243eb8c9a1ad42ff83af0c9a1d3cbaa86ff09b6120a0b8c2b70d761b3c20984c5029214ac9c6897d115e25e45e4807d09f633f4188888d111e224c05480ab101e21d499a879b061e128c0b880e126a203cc2d783eb016e52ea209c65d0d2e2f52208c135020110363269467098235421e8c5b1107109663468258874b0f7430b419b8326066a1c7c25b2c850a560988fc282270a5408942a1882210520eac51f03a9096610c83a48407) (ReplayFast.packedGroup 6 0x46b42d6816f2426239490c86fd26c200c414482910de64734a3d836d0f860cdc95c8e9a8063059c805805b02de484c02c843900620244996920b08724744235932b18e100c6033805b11ca48640ea86fd01ea402c8d6809901d2482c02c8dc908d64d841448291239a00c41b681c5066e138c1838497046e57cc222401980ae402c02b813d0032484c885803f242e09d48d685ad2a962e3c02e8cef0f221b7c37385e704761f2c90c86a127aa1bcc144872300ce510c1ad876b24a5006690a9217021a1304885803f04ea073400c83d324160d8c2aa819f0c5246b42d687bd1cf62e3c01586c511460cac009419f80b2016c885921524321ad48eb83310055043602d910b007e1eac3f387cd27aa0a242c98291239a46b4aa183072bee03b4086401980b6442c01f921704ea48540e691ad0b5a067c20081dd01b20064905883d106e0d8c2aa87e70f9a1f04aa193d504da0c1c1448593239a0254afb41dda42e4834afd92c72a9500660cf840100b2485406c91d12416155400c419f833e10c200cc0591b5a0e548bb846908d6319c9078017003211645f1419f85b610ba0b1d17b221e084c913405780ae04f20b0c16f007a552a0afc6c125a5056e99d857b0fc904ae1278bbc82331cec2c081190e261c3446c869882331cec2f888c1117e236c45d870a8223380c42c88510fe622f46728c23049e4c8c5dd4107838a1c6c2d993891bea379cc0b816a81f72fb43b382f7165e18bc5e240cf98f230546378b5f1b2a206c99c82531d9a2ea2052ce0b1d8502866148c0707f9022e49c872280ab058c1fe402d8df2158c2b586b68027004c05084d1002600b4bd18035188e195c0a987570142130402a80d3005626d40e28b4f18aa022c628842118b22f34bbc8ba7127236ec095935b1a7500b6009855b0142130400984d118aa00b4210808b18a100b6050801309a200b46298035188e316c2458b4f0b0a034c02a865700fa07142d08fb7066e1f7c144804925c5028600980d30cae2d3c01a8c4700fa00ac4da81c5005a314cbe18c5b0b0a122c3c3938b127e31645e685a12ef23edc5d389392056105c6ac83da80ab0c8402a8c5900261e1c21084c118a2022c2af8c54811700d4623802d18a60e1c32b80bb169e01f400980d3005626d49a8879510a2102438b8799107e0524778837b023a11bc60494012f46161462d40558142022c02a8c5481432f3c5a78013214e0b74bd18c0880ab00d46238b4f0b06179c32b807d0026034c01589b5005a314c05081532f4631745e68c0908625de408e8ba71272079c02a87d50451028601a8c47169e179c32b807d0026034c01589b5005a314c62d8665091659c49628c510c961c8a045c0130ab6058c01a8c47169e179c00980d3005626d40e28657179a2674bbc8c51174e035449c816b11d6367a01acb4f0026109462c808b18b616040168c530cca00d45e68c5d0cae0284268841b18a202ec2e5877d19ca0f8445e85f3072e30b2050c013083600d462e8c550d7e004c0699517169e109462c808b18b616045e6802b136a00b462989cf0cae314405d96710b961df44d3807b07c60f9446388bf1086215c45d96e708121ba41c6408b8026109401a8bcd18ba3164069802b136a00b462986570eae5e8c20d8c0918a20cfc08e86710176172c6198c5502920fa201ac55b002500b605080350d06004c0e297830ede022c3ad84210332381c016872a811700d40508013038a5e0c1798bcf188e2d3cbd18c5b0b0a0b6477a83850cae01f4045802b136a273c4e98c590e8659c4bbc8c51174e24e40f385150fba1f6c3ec87d70e26171c2e4881911be230434c8c1b078a5d1c2a2862d1165028601a801325b210e477a838508363144045802b0cae38d42ad8c5518ba5b9c43d88551c06109462c408b802613dc32c40558292302419f865710ea0deca1b80bb07c25044628403580260714bc1801300aa316c71a855b01a6545c0e28b4f18120b641828289037a4c4403b8035188e161404587872a565e741a1926481172d3c009805518b606f403b8035188e16142ad8c5d0e76199c069802b136a38d462a84690cae022c056842118b25de449c8ba681171afc19f843908b2115cb73814110f221ec421883f0fae1e6c134822b04524d442ac8def24ea07b41ce83c480ab5f2433b892f050a06f201ac01301a600ac4da8657084a106c62c967118a1004e02a8c570116316c3a28b4f0142004c20e8c510cae06dc05282d905e6302433380cf18a63bec08e8d2f006a4c3ca848220819f028402a80cf26d2195c62b8013014a0bcc604808b18b61d145a7841d18a206dc093981501f613fc44693391d9a2a1a07dc4c1291226a2067c0550142195c62b8013014a17fcb2f808b18b61d1420e8c51036e01dc1ec83d301224d4498784bb0f36436462e88930c4203eca3a40a580aa028462b808b18b61d14009841d18a2195c0db826b027a436403b83d30662049c9a8802b12321e6c62a88931d9d015662b808b18b61d140508013083a314432b81b700aa01dc1e99351261e1e6c86c8893024e3bd427f8919060a06144d44055827a022c05088d10056429c62b8c5b0e8a2d3c009841d18a2195c0db805518a63bec6978035261e086444693391ca62a1a02ac013011628c45e78c5701421844a6280548117004c12980130142))))) (q (q (q (ReplayFast.packedGroup 6 0xfdcb9b826908c9005e12d825320fa26940cd80cb0582367c00b852509de01ac19b8d8b2dad005e129907d01960b046cf819b134a096c21a83fb0382005c00f80a302d605640e28337064e10ba065c20727c2081205bc75115f9020e79993cb040901a6a759466806700cc05b839105b601a412d801280d3107cb768cc118ea2dcc4138271195d00ce019830b005602dc16d839100ee049c034803100b604ec01f80e9038607ec0b788fd002501a601980b707223bd451b40338066020c1858069016e372416d842f0bae0e4402480151ac202542328d8d01960eac6f583b302ad032e233846508fa11ec63e403381060c2c03480b71b9210a41c882db009200cc03b85a50a4a37ec69581c301965c9c6b4847c8197179c018805b0b464464b23924681070c2c03480b71b9210a401582db072200cc03b85e7010616942928dfb1a56070c00980cb0062016c0fd88fd0b4605bc80c40cb816e372421480830a4a37ec69581c307225c9c4ab90a6810702dc1c882db085e175c04180cb0a3615bc2ef8915083e28dc02c40cb816e0e4416d830b1b9210a40158dfb1a56070c00980cb16be2dcc5bb94492bca2de432490a6819702dc6fd8d6107220b6c21785d701063adc1858069016e37242148d2b0386004c0d6839105b600cc03b864711c237dc32d90a7006201640fd83bd01b21d3418f40838ac65ec404140b79ac2050c75b80951ac20c2c0348049016e10bc0a180cb04b6004c16c807703f623f4a4784c1083e11842338ef51466254a065c75501962f0475b815513161a945f14143816e10bc2eb825b061601a400a814302ca1d5406585ff06021204a998199178219343f441658286096c00980b705b201dc0fd816511f907ee0098827018602e44d841658982096c009830b016e10bc09982d900d20124a47841f08c219fc23d895304a2119a0a1c25b00260c2c01580b7085e175c16c8077083202cc0ce80cb018623f44329449108e579443440c39982053c41340b78eb64e24210830b00d2094c45a80b7095a2f0205bc42104b601dc05b813f0c8102de03b82d904b617fc1858069084222d45e08143005626d4009875b271201240198015062e0d3462f8823103628fc2a583b10f3a215c99c80b704fe214c44b82430f1203bca2940b7816e214c44b85d101860e2c20440b7816e0382096c01316be229c59280b9029e05fc5bb815316f101a62ff825b02ca0e44096842f0eee4bc4034831100ce358404a85d903f60ccc16797270e6a37da167cef5059e0aa45f141fb82ca0e448538165025a1ddc188949900ee00c439a805b01d20d146f94165825a4bc403183111782059415586e282cb4bc4096842f00d2175c3bb80630c022f040aa865f04b60adc09a82d90622019c02682d702ca18a435289131462152c5fe83b1055e3bd40fd8bcf17de2334aea41fba932179c14881fb23c246a439f920482cb04b421792f100c618040348bc102aa0c446b080951dc64e641928e56825b0c44189855105b64bc40318bc108421d6c9c484ad0bf207140338d61012a0cfc09683210abe0592096c2d7025a28c219fd3ab23950c4e16d825325e2018c210875b271217e4188826105b2071412d949900ce01346b0826f0eee179c15586fd05ae52dc352891314622ff41d882af06260a440fd91e123524f6490241fb85220cfc109855703f61f44b25433fa2da0ef486d4313866e01dc19f431184a64bc41898341085e0c4403443418eb60b6c9c481c5186603243ef832112250c4e70992f100c61ddc03b831100d210bc3ad82db04b6071461982d917821f7c1898dc1067f0c842a340698bae01a2188c3d507cd0c2e06b81848047008c12642bfa71e3d6a15ac5ad19124f8cb85411382de1b9c089428582ba11d213fd35110fa2eca13ac48d104909ce1e183b71f4509b63378ff284d7116407f4269980252fa121c8970486214a110c1c5037a5d6a10dc3b913ee49ea0f6cfbd07724a120eed2152de2445a0eac51f0705067e064846282c70bec916411ba232010413f8356821b08ec12795f9046503a63db80e9021a3ffc80785af1fc2073402090170a760dc41b09019047a0de46328f8b191208ec414821b0af20a242f3872325724afc3df81c326ce17d430186af060e100449b40e986e203a2086c0411ffe40642d6810d0bce3222086d01709060434be19172821b120c27b8c7700823f8480b853b1c4a403402c810d08b24044b78846b0b025faa086d01b1312016a074c95518c901060208ec081b3179c06c91190c1a443a06cc5e7018e17543068162807f0e9409e4031827a0e9400cc057027a485c8858275242a073400c900b007e016c0b7816d235a16b4018810d239a03cc14893d50f861f2c3e392bf0f224c0406c920d2bfa57ec98680e90236017c68040d9a426036490583630aaa1efc305842a821b015c09e910b242e0064805805b235a16b40b78031021a4ddc183920f24260414ab78625033e03642528e2e833f015c8858275242e00648058031241e016c8d685ad02de04349bb830726620a249ea87c726021f2c3c887c3257e4a94ab782af02da00fc90a920d2bfa57ec98680e91cd23402086d2b90f862314215403180ae04f4018801881d302643e187cb25724afc3c8933b2bf602bc2e885ed11d900c602d80f5242e442c13a81672016) (ReplayFast.packedGroup 6 0x1084411879d017e036406596cb0c6603945b740e9904e2dcc6608c750b0a01f47db4041804e096c00982d92dda13a4210804118e9032e013825b0026035c01589b505b200cc21780cb06a2208c3ce81bd01b203a45b68271194103a6013825b0026035c01589b505b20d44411879d006610bc0de89fb165e19b4129844881b32ddc4fd8ca8819706f43828747104a31e46548cb317de11dc3368c22814b096c00980a50e9a1d1c178855b1981029605284250066009c12d93d125260a242f390bd20864f8c83740bf995627ec5bc40a584a6009c12d801306760b642f380a501ae107405f882716e628046608bb7194a06d450885d11046206c44a9339016e23bc72982f303d62fac19a859d0c660c3415396d50a6e074205fc193093502de12d8013104e2dcc6608bb7183e199cbd4822d194a107463a40b1804e096c00982d9291d0296013825b00260b6415b835110461e7412d80130bfe005c2f390bb217a42cc7e985370b56410c27a906f11ae407c47a821f10f9028e19285f31321020e07f842e8103094c7298bb6804f009c09e405d994a209c6608b7301760bb40614029805651240148b7905da3322013c18505b6096c15b803307ba005c00980270d6a261c9b886290122023402e89311326519c03accc307da32da034c029104e0954661402980d200aa013c1850056096c00982530066107416d8077004e00a4291806991fa241c19c8553195500a6013825b002600cc1e9818505b65c9c77a85e505da01a4660402784b6004c1298033083a0f4c0c282db00ee009c03a9727214e3bd401482ed0bc901d612d818500ee0b6c01983d3083a094c01386df0056004c1d783dd002e179c2918031098a4df41b98829105a4afc980850b245237c48dc40278026009c47e8522804f004cb938ef50bca519c013405d8d6a261c9b8828509c500a605b8cba804f0bb46604017804e005c20e8028804f009c18085ff002e175c013875504b6094c207840b0842107401980752932020402e819b134a05540cc816b03763b0cba98df680bb004c19d8017004e06a42ff840b05b2107401985e712b64e7c514809900ba23d498389b5116222dc1a692b90f22208c40d82372b3e1e740a3887d01b601f41bd82fb1316305408e8c7081032d7c4e38e0c80eb005c12d8013004e094c205842105b2107403a8dff01ae262c06482b7069a207c4028081291e38244259059176e111c6574081804e005c2ff825b00260b6421082b7069a208c3ce85d7081614840d48253083a00cc2f3808118025e246fb808310ee174c1e183b90436465493c8211017d020e00980330bce04b44ad939f14523d6c3b688f510fa0ce2040c5b3003a461203ac2fb004d01ae0ce89da804f005c12d8421083a035c0358a31004e0ccc6fb402780d628c400b841d01ae102c2ff825b004e108416c80330082107cb0884570666254c13981ed24f101ae00b841d027e102c2108ef5083e005c12d842105b20106009948f16e6209c03e81fa804f005c20e840b081e00cc1298601014a04fc489804b1af6005c20e80d7084200cc041802704de01d49b4833325562c7a013c01707e24aca00bc027002e094c198825b05b20f840208013005606c41a688230f3a215c0358bb316da31bc4f2885280d7525c592889728962ea2020c027002e0c0417982ab04a60ccc198825b05b20f8421282b700260d3441188950082307c0408b72808300aca3396ed00d253b42608993091234742314027827a061403b8029084a005c1f0802b04b60ccc12982b70026009c411879d0082519ca2482bb26a232aa020cca5104e02c45db4027a6d650746614017804e005c014c0330279009e01380170bce0ebc2ff8425014601dc1ec9499005200c4020825304b601ac15b80cb0056004c1bc834d106620b440d87cd26024ce406c85d51c6e142ca2488ee81b3179c0ee89430235032e2b694428053028c1ec84250bfe0ebc013801704a6096c03586010e4a024404689110412098485383090ce6261c19b89db19da48b41fd897b0982032c01486f2819704a4a0494670025028e00b813c80d7009c12d860102ae35d41e88e150962021a014c5e70b4a149464494430ba9009e3f7801784a6009c5188125002e4cf40dd816b014626cc1fc401784b6009c5188125002e01ac1fb817d07f25cdc7af85250a3a028c0148bc1035a071406580d909c61bf463e82c50bfe17943c78cd11391036651882d902ae17fc32f82c513b61b7c41a86290bca179c9cf895b14523d6c4e496231976004c01585050a161e0cae9816f117214dc40f88230f9a23d43ff879d05461eb443e40cb804e28c4035817d0d06055a035c25b004e01ac19280cb084a1b3c3a88a31002e17e40ab85ff145a1a0c34080e9032204d426b9293075e1b7c2f39399010e116c98f801f01b20fec2f285a5273e28a42dd820d056903a60138a3100d61b3c0ab868101961d440928a070c8e0fd409c89351a6a037a06ccf5b0bc9032e3a88c33085d01ae12d802714620cdc6cf86db058a055a013c25b05f601ac01380cb066e367c36d8b810192036407f84d3180103663aa8033085e07142fc94288197065c013c25b00d60bec3aa83f702fa0fe4b9b8d750a4a1474296802719da300433b83371266032422a406b866a4cf406b81bb02f2032470a826b1366)) (q (ReplayFast.packedGroup 6 0x23f448386cd0982211c231848910920e84250895280eb009c00081e704b6004c16c842506620adc1a6881b267210740408ca480bb009c00082ab01fd00a61ec8077004e096c0098425083a000418082d900ba23f42608265097600a2034c069084a009c000830116ee096c02082d900f216641ec83cb2c22605422593bc80d3009c000830116ee01040198b5f091612345b981bd16dd005612e88688003009c12d800100d2153c314801708ba020c3c38b190066384c22d842f288e4da400a944d0bae106425c86010f161bd403a4083804e0004034854f002e020c32686f5146224240ab4075932601d40134083804e096c000806908ba099419b8425002e17cc4c9862900eb0b6415b801311fa01d2034c253010600cc20e808d0122009c09a800104b6005c03487510c9a14f407e86fd0dea28c444f8461126219ec396810280d3009c12d801305b2020c01984250126094c20e807700d1024e013825b04a6020c0198425083a01dc00980010c520b6413280d1066a0c8c26080b312da57dc04980a50d76228c40940a5804e1a940ab40938082009c16c8a3105e219ecbc985048107094c0138017010603e49b14083810617fc05b80b1014a024c12d8013005626d405f83df070a17fc4ad803b2932009c16c80170bce0d344118a2910ae23d49838e3728b622c4b8592bf043e57ec92a40bf804e096c04185ff016e02c401d80930026000431482d90bce2f6c489813f0bf230043268a290d76188c63d85ad1c6e083445140b78106024c013825b002601042ff82d9002e079c4d2819b2c7212141ef88691752392c2e88c6f084251c417d841e816317fc041939f03ce024c013825b00260b6400b8253271e0f7c4348ba91c9604fc2e8947118dd029601d80830126096c00b85e7014a3cec79f8f490b563222052c03b002617fca4c802705b2005c2f380a51f2e3e4c7858f990426338498689b511624afc1a695fb10364ce47b28e5311e902966f6882d2602028c10988330f2620a495f92b9002617fc01382d9002e02941978fad1b6e26d41a6881b26723dc446e8e532b1d029600b85e71c6e4c347b440a38bfe005c2f38fbf261a3eaa049c5ff2932010400b85e7075e00cc01d89c717e6123c24e809301463e5c7d587530802088421740a3808217fc1d78033138e4e3c2594093877e0f0c03e901f24a9020e013825b008217fc16c80170bce01e40198b5f17e6123c24e88d71472094c2d6812d077e46fa03cc8a7004e096c00985ff05b210742128b6d16e64a442a9882300ee215c1ef8253070a516c592400180f2009c12d80410bfe000427b875b084210949c48221038a17e4949944727a2032476182d70d0e2f6c1b482b2800301e412d85ff0c02024c217800104ca23440ba8177019205c43584001812610bc03c85ff004e00048c280ff0192099c01382fb0056180412d85ff05b2005c19b825301463ccc7ad97208003024c2178027002e28c4041837d1212096c049808300f2005c0ab800108c61bdc68b40018026009c16c82b700560104518842f29c633441a6881b267217fc2f285050796005c2f384571456227c7138e232c6e14c412981e70c6a087c875800108e640fc05488f503de100c4b74083804e020c049c5f900f2009c12d8041002e107406b944726d2106405280931462107ca2684570d0617e4058895307024e3c9a340b18bfe009c16c82bf2e41024e01380d70c02096c2ff82d9002e03248c287210dfe12f404940a5802e17e403c94470832009c20e860104b617fc16c8551014a0bec35884810ce600841418467098237cc6e98590814b009c20e80d70bf2180412d80411462107ca26946f0d061dc412081a709de0cda03cc03307b200cc07f8026808317fc01382d904b6004c02082fb060201e4210842501a60714be18033005654940648221136a0d34761881f16be30545ed8c71100a094c2238ba880f3009c020830105f6096c00982d9002e01e40588b73014a10bc63a947101c601f4661817f127202e45db40a5804e01040588079083a0294326826701922572052c02704b6004c17d8c1f083a32945b981b505b2330c473881b26725ea44d84079804e096c00982d901490106013825b00260b64020842500f20296a47882680f3009c16c825b0026010420e84250196029419d81b52ba6208c40d933901622dcc4fe8a01194a02dc05f80bb024e030c26680772d5601e49b1802b02d202a4129818f176e03bc766811e8197523c66040bf804e096c00981b50082109416c87472ba6208c44a80b72a2a32ba05bc02704b6004c0da82d92ba6208c44a87470082109420e80a5287618a405b859d0ea202c41928a071036203c41181b50676329465b8c3f02a202ec28c818f17d604741798c1e816f009c12d8013036a0b64ae98041084a5b2c05b802b04ca13041988e30816f206c99c8041084a009c12d801305b2599c5f582f304a602da020c02704b6004c2ff82d90bce00cc06b802b136a5bb402082f106a2208c40d879d267203a421081bd017e2d7c4348c7918de31ec6388253287619945d48631050e21f47298ecd1cdd02fe019802705b217fc12d801301ae00acb768041136a0bc41a8881f11b603a40de80bf114e20943f585852ce902fe019802705b217fc12d801301ae00acb768041136a0bc41a880e9037a) (q (ReplayFast.packedGroup 6 0xa24105846526620c74853400587a60f6402181a50d6a2fbc35383af000a098481d90491f8a0de44149035257208da002c3d90086069435a8bef0d4e0ebc0029129014e26f2002c3d90086069413086a7008a0ebc0028fef1fc63fa47f2899f272e4f040f896fb1052003c00586e50dc2181495c92bd11523ba496d8fdc800b0f6402181a50d6a2fbc13086a7075e029c4de80050f4a1e34aa590e6814f0ab4b7489f308ce059c04884291b92037c199810b014e071483d405da08e0a6c8ab4043808a010c1d783d903ae017434886951f1649a202ec1d700ba08743478ed524c501760eb913e808701140eb86b5075e010c1ec86b3227d010e1ec8043008a075c35a83af0d660172021c045075e0f6402181d70d6a2fbc156829903ca3e2c3e187cb257e1ea443892e5092611a4359926724b21f8424b91df24aa14e48114045821a0ebc02283dd2032016c03b80311bda20cc3e6882925725bc44628f8b2372175414a8289098602640af8307063a07ec118415f81fa5584165884509d60cda086c3af00ee00c40228ded10661f3402d815f118a3e2c1ee924521fa04348db415f80ee00c41d780450a9237b4415876902be20b498082c710661f3402d8059118a142c2de822d0a1e169c2d485870d161a4c70d8161031a05bcb41415f82da16041e9822d00ee00c402d83af008a37b44168829257220cc3c987cd118a057c417886f00b246bc8dd816102de4de48da8459236108b602d8045075e01dc0188f8b052237b441987cd118a406c8008fff021b16b407e861b008a0ebc03b80311f160a246f6882925720db41c98129108a04320b6c07700622a04022c05b00ee00c402283af223215041bc88330f263f841ee911702da18a441492b9105a057c872416d874a0ebc02d80770062011488c854106f220bc43780591712124c0b68289075e016c03b80312236184c87b911900b20f4c8868fe108d64444082822c82db446c03b803100b601141d791190a820de44158769105e21bc4678dc300b226f41d2911717120e249e084950a22181437383a90b0d058602283af0a8214a20afd3010a8201142d692f7260e058471f959f0b8217ac0b6802902bd08de99d832903f508b61b896bb060e4bdc872422192820c6a00cc01926fa4f3c02d410b9b9210a423288f32f06205c08580a68437432c512897e841b460c14b905e840b49346d6918c8403288c85041858aee1efa089c53f022505fe63d817f0b0a0612083c201040a041c0654209836a50841a642078492091c9c28675296d041e09987572f46081c03a8939000e041c1ff420786065e8c608808a840b08040e281012f865e8c63d81bd019604e40918075040a105c49c42058bc63b0c00394ff05fe339c2554201827a1d5c0e28347005a080408097a318f604ec09186b905721cd45fe83b1052e2cd46f786f2840304f415c8d4483f708ec094406f8b021eba01ac19106d601bc15b8b730e9200d432682670dee1bec4c38db9098213742b9859511e212bc9e28cff1e3e2d4438685cd1646177419283e107de15745a34035806a2de2037c03516f25e8cbe18757038a193437b89871b7213741ee806f13d607ce1268128806b0dac01a81fb157d00d60f99449006907ce0f98b5703f707cc1b586a916e507cebe184c108361d5c1b584d116da06442e5803516e20cec0c8873d114e00acbb3976b0846341c2b3881a81f715fc0c84001800203ea045c001011507be000841083db00044b941eb80020d220eec001040107460008c76838300041da4101800204020d3c0010efd06860008618833700043e7419380022e4a0c8c00116e90616000864282e700040b94181800232720bfc00116d505f6000895e819b000406641798002325a0bbc001162d05c600081a080ff000403f416b800214ca0b4c00112450596000835882b300042ed4157800245ca0aac00104ad05460008946828700044c7413f800207ca096c00119f104a60008722823f00043b0411b80023352081c001199d03fe000885c81f3000442d40ef80021c3a074c0010d950396000869a81c7000461040d980022c4206bc00119d5033e0008cf08197000421840c380020a0205fc001177102de0008cc4816b00045f640b1800232fa052c0011881028e0008ca6812700046634083800233ca040c00119ad01e6000866280eb000425340698002120a02ecf8b21410106000855b090500ce13b85b5048100a605c80b525b5009e3268d50802f5064a4086ac8003000419980690052009c000825b0026035c01589b505b20c04178835110461e7402080171bee00cc03e887d03f6094c2468bba806709d44134017804e000415585ff005200cc034805d273e1db406b802b04b6004c94982f306020a2402082d9002e179c2108221019e21dc4b181e520ba1f243e385130b56233c98089510712028a02ec027005200040199369288e0bcc00b9471085e029c0e28253127500a602e802704b6004c16c802911f9017603480270002096c00982d9084a0cc415b834d10364ce420e82f3194a307c76689b0805301741e58601005217fc013800100d201d49cf895b2cbe0aac198802b084a0c041448041098205bc430844f29d61a3437381810a2d01d6013825b00260b64212800100520aac19882b7069a208c44a802b00824da4180801700ea) (ReplayFast.packedGroup 6 0x402181c501a6156c1d78e0b0c660d5418e924524a64edc39a96d12f06205c6f0407d804a010c0b6855b00fa1d74194824f000222ac2e6831d125a2274bcf96bf115901f6012824f02da00942ad8b790652000403e8355164a18cc0d780b90b9a11e4378807726822dba03ec04301a6156c4528ad10652093c0008ab90ec618cc05c88c108f25d8c46d8ac703ce55e455e866705be306a012c16d01a600ac00981b1075e382c0b6812900fa02043a38043038a0d4c40f882310421f5c40288db0f3a230c05681e701b200942f880e10e260624072893d2a0e039c60d8001294e4c4459f40e78ab62de2072c07d02da04a41d78e0b0102004c0d8874706a6207c3eb80ad03ce036416c813d1ab20b644ee801305d200041718043038a0ebc70594a725c6122c59f40258026009416c9487011100962ad875d0362010c49e88ad004a38d432940d985da1452056c01303621d1c1a988211186208c3ce804316f6156c49c80ad1112222c176893d032902b62f880e10b8a18e2040c0130e8e010c069855b0322069c1768351145e207c411881d03ce1f5c3ce8843117608ac05689fb1272036404080e5127a38d408140e59272046c0a486eb2dce131c472846c815b0bb406981a70ab60ebc07280ef1272039c49e80ff015a38d421c886700f1039e4e481bd091603fa03ec013008605b4069807701ce06440d3807d05da06f449e80fe81cf004c0b6891f05b2039c0c94195804a221471a8880832701dc06981bd032611c46ca802a8327122c3f540e780ee004c0e2807d0fee5494073417b8da621fc366864e82db0ebc034415f865604a20a9c2951e5e0a747a4403983ae00e20a7c9390ef504ae1eb9289250e42ec094914b047640ac8e4829d26a5046622e931e82234d4c8e2410d86620002084c3330001010e343804281c754cc2b8873481770f041e18f78816b58dc71183c3143d02ae2da8551048102a6054828d052e440a054d08105164112051d6b1141502863d8807b86520002030c2f700022cf40bd831d169500b60008e01098200b403080010016156c61297870255018670084c1005a01dc07180a30cce093c05f81e90ba2361408b8916805b03b42ad8cc901da02dc03d81af01da1cf46548c23141202ec2e5824f17761ecc991811102121fb43f89339100a4ca445e8447015217ec2f8400b8c660462000c0b5001600b45e780ed17de043439d87670002106c70084d1014206bc5f28be90b961afc0558bcb067a2cbc2c09671074601dc3338060815700b418e8bce8143002c0168bcf0ebe4be40154001801600b45e796d1165e2f6c005802d179e03b470580cb0ab607243af84eb000204f4bc193911ac20284091831d28e2318c6ef845f0de50006005802d179e03b40008bee80c34c545e2402d816a02ac5f7874b00c2002c0168767038a5e8c080841b178a2f940158b2f0b960b846838a032946260a055c0ab016a04343a3802d00c20cec3b3800b17ce00ac20d8e35284e2f945f4881b0b961afc26384231a0e1a240c6410d8016156c5f840ab8016156c5f8802d0056002c03080b50cca1d1c19d876726d6208c40d88211302261442b88c308362f9405d85cb1216344c3a0818d0b7216dc05486bd0d7e5322042c6c11825018659780b50ece06d41a5806117de284cae98967103e17145ed87d700fa14540a781e7016607ca030c767010a25ac411879d10364ce441088c300c2207c3eb874b01962e6c5ed85e300fa160cbc9822903ce18e2042c00b05c25e8c5e2402d81a6002e3b3810d0252002c1968bf08017043400580b517d60cac56984c9063a02ac5cb400b8656002c05c80b50b9a2fac0db874915765de40a98adb0fe2231c4769323134e17c410b8ad717de0be407d400b97d606dc05a85cd0e921324a76800b1c0a24742f7888d28e614dc99c880f129a252c9ac88ed0aae014c04281c3075e15fc1e183bb07821d641818101125200b49254153816a2fac44a815327ad0436127810c82a70cb43b2410d82be13045f5816d021a059c2628765032e054c1338bde821b05b40af84c10326054c086419382be25140af89b30ec905b65f581b702be2f3c0b683350982588cb768bef17d602d43a48b2f19a21a7c75e946482db05b45e78beb02be5bb44a2840519a105b63b2815e82c34dc43cf975482bf2fac12793c5179d02ae9eb888f11764cd4446880f036e1d24a3e86ef27524d14a8d80ab01e62e42086c33504ce2b6a030c5cd10fa018410c88ec8217554c0fa40fb808a04f2076c30301da1c942c7975481db1d7c1818e0101da0ca407d81c908360c7412781a92f460ebc34384f71e6604ec01f86b70cbe310c0858191165e2c9c59e8b4b16e21c2469c40fb87ae3072076c3290392310c3af83032f46156c127831d0ad2547c1a38a3b01f603b4597810d0f3e26ac379917917b5043601f86b481db1d7c0e48303049e5e8c18e82a104160c0c0e4875f0f3e4dc40d480fb2f46310ca8f83470d0e156c799831d054228ec07684f716be042e4d583690de503ee18193b7032903b62b881a0814f24e40c9405d83f2014c61b40438b0a03ea007c1a31081002e2e68b14800b0f6402181a50d4e01141d78005224a411c8ab805d133e4e5cb7d83d31052002c07685110c0644cc95e83990736100423481c0800b0f6435a8005008a)))) (q (q (ReplayFast.packedGroup 6 0xe9400a809500c6003402180470ab6034c0e28023066e10a46e489dd006e27a43d1846080470a2403b800d004637bc0184047802a01a201bc4c100020034011805b052201dc0188063025208ec01b84c3234e58648004037801a005404a802300ee00c4000805b053a0a44031807d03ce01640238129002623ac166813b108a1ce40d680e101b20ef401b881f1046074441788db112a21bc9aa809e80fb25542ea84ed0a1a01f468695f68047018c00a801305ce000426780d6802b018c094800d0026010c1d780fb043a0b9c1d28f8b04760122006c13500c6010c094800d05e60c04155833306420054033827b078e4c449c282471782008c04a84a880472f04033809102ba4d6c01181650a06119a00ac063001a0a24180800b00860aac7c5801306660bc4152812904760e940a0863701ce3a22006c00d00c6010c00a80dd060a04d406f8da91cd65aea06fc12901ba142449c8305058a02444fa824b04fa0414232871101a6030a06ec12905f648b4b4d86231782092c6008464813f0da424885810cca1a6200ac00d00c604a4021806f0a1224e400582d9002601dc65e801480df025417d96b1292900360008063025204cc16c8077001a01bc3cf80df10be51e405980dd002604a4072823b0412027a06fc135001a56dc00580df00c60b64009807703ce137c40f87d702ae08a206fc001001a01bc3cf80630252037c04e80e5a0e203a410982d081bf0004006806f0f3e018c094823b02660b640098077013a51e442f80b30412027c06ec977042a5a3a04fd33b0fca1e4466d409d811a14f41238bc101a20d7c19b406f826a56dc00581db00c604a411d804304c204cc16c8013056614c41bc8473105216b495c92a5267608d404b809d00de023406f809f048e36ca04fc2af047609b40a781fd1c4d01be03b81790302074471180dd00dd003600081db00c604a411d804304c20b640098077060a1a1c00682b30a62287c23985ad013e03940e883790e963424414882f103e4ae44378805267608cc11a8493013a338c06e886a81cb010c1d28cde813f16b4343833b00ee0ebc1bc823d105220bc95c886f267608cc11a84950926025c04f809d03721d3494880df01ba207c41188051086063c671846f08ce11942608453093e1ee2006c063001a026e18280cd012219343558129026604d419b8207011616243938bad08b204d4bb880c2801b018c182864d0d5604a409981350086026c1e39311048e081c5e08175001a118204dc06300cb022c065406386aa018c04a807b051201942b98213043a016c14e829100aa039404d918681cb01ec144805500c6025407296172709039612786ae80cb018c03d828900ca016c14e829101ca47543cf80c481cb01dc018809501ca05549f240e5a48a166c92195f7060e4bdc8db406580c6025403d8289041e0a2c14b81d70f3e0d6c82f9083078e2284351406380f60a241aa80fb043a0a2c14b81d70f3e0db48414049a4ce04448114043808601ec021807703c2006c1b8835500620874107820c8087012400d837100ee004c1ec92f11ab201940318129049a08ec07285c5006204d40f7800b00860a2418281d50e65010e00984df1042230c0e8818100020aac152833106420ccc4d381150532039c0218c7a81d3456c10991a881cf004c2d693531c5a5c3c33088c501e6182c3e187c911ee4ae4467823311fe52ba072c2d905ce39d4742935300f90386114973901b30d3468481a681af002c71940bf8e92526a05cd1cf1a8902de127802c815b04a4030c061065a0cac18e83291f0d0186076855b06522ddc5bc806100aa0c743da40a18bd20632049cd450001021619481288103411c82f82111e5901f64bf821b043a083c8b04055824a070c09d402d805a2edc0af802b02520cb418e8bbd01422e8a016c89702be00ac0d780bf02522c940768bbb00aa2ea420d8bb32ce201dc98a83291742000416e802c80ab04a4076800a808707446278aff010a30e2012c299252d002e0b68025037a0094093816d0016034c2ad83af00ee02b4094801305e2010c4ee82d905e6240c03e8e11049a1cb4a6f404382da0094056812900ee002c0e280d30ab6277400982f116ee284c1a7881f0fae0cdca2683050872010c03e8e6a80872ddc1d78e811b3e079c114857f02fe050c43380d6804b05b42ad802500260bc402182d9069e206c407881f100a04a400581c501a60ebc705806d00aa4f4409c92930d3a0a2419094a70556045c2e989bf2aaa2b9c3038605061e0af46024055875e002c012812900da05b402182d90ab6004c17880d300ee358404a807d178201546ac8939019501f605980d52f2603a436988830afe2dea02ac55b075e032c0038be30556189c02a833680870094009812900162ddc0b683af1c164e4409e8123024a318c036873505c2308a012c3af02ae13ac03d800b16ee05b42ad8c23016e32cc012824f177500962e682dd023a111c0f48671100e361446192ad0e29002e0b6855b004a002c0c8832900020bac0408092801705b400580d30055002e03e8743004a05b42ad8043035e5de4194824f00162ef2056c35513b9002e00082eb0ebe002c2609388808701f43a18025008605b42ad8329049e00041758081113202b433c9325117a200407b8736815b173400082eb02150206012816d0652) (q (ReplayFast.packedGroup 6 0x1bcb78800100de011c1de803880df003c0068774809b0134000800f00de1ff412f94c680df003c12f90da809b000400791f901760132031c00f001a06aa026c001001e47e41e69654808f003c00696488073003c0068958804b156c4e69388802f018c007c06f002e00941b6800d00de005c012835d001e04e2012c01700de000402383550071005e00b861b008e153c094808f00de0034097845d027a03f46008433062a09344a48336802f008c0378129013e0b0405382af04760004023801b001a4a4c0268017004a0bec3e5800b27a21e14040807d085d01360069293004601bc094809f05820b0c157823b00260b64000804700360a740268191004a511c17d81390f9209349e88b77035a233c2e2862d0c662054297807300fd027e023922d033e0c1203ec3af001a4a4c00d80250f861f2c95287850796027c1e781f71ec101ce14e83af001a4a4c023801b004a1f0c3e292b9254a1da4039807d267602a434684bf209902a679481f920b5027e1e695c1232d0206227800d089a1ca48d1407d853a00340a9906104b242f203ac3370376397a039c00d29ee506c7e3406f854a008a02cc2490aca53fc9a18021087d0136006804c80933e2c0068031043e0122026c081043e3c6a023c04700461e5c154800d06aa01341ef933f014e01649e880c280b3008c0238355001a1e5c02683df267e029c094861b05521aac35280590932188c7698021109a0eb202cc04700460d540068797009a0f7c99f80a702521aac3cb80fd055230f47288058809b008c1aa80470552003402680538a124f44053842e809b008c1aa8129008e186c154800d009a188ca9f8c010272178c0e2842e809b008c02383550582029c35286ab02521e5c07e82a9187a39441228337037e10ba023c04700460a940008355009a0ebc03785730252004c11d833b00a65bc4108828f00e501be02683af00460d5402382a5000200341ef933f00a65bc410f821100dd0136011807d009901ce0398fc720c2056c8264073853a3ff48d2807322c50136026802306aa011c152800100a65bc410f8211013e01be00680171312417a029c1290476014a026c023008e0a94000807d0099014e006815329ee383c41492b926763c7414e8f72809b003403a933f17f6591c02683c1077e42ea026c00d17f6591c794844d0966031a023c023054a000402381410152014c1d780ad2b3202f4026861f00dd02b61d78001008e00341ef8201267e0f3403740a986aa0a940008047043e08440948201051e01ba029c023054a0004023807d0402014c1e6806f013f26bc232407d854a01f4705406fa3220a74829405380460a940008201001a00ec0a092970f864a940238075267e01bc14e90252322014c34282af245a496c1b380f50d86471a037c2a5000201d499f8201001a00ec0a092970f86011c645844f00de414a03ac00d121d01be95282a500a6155c34282af245a42742729068808f0034791829d1f3500c67858f9926763d92011c00d0279005614e8ea8801b008c1ec800d00de064416c83550026342440f88db0e9604a411d8023012204d41d780150002098401886290f3e0274a4c80a7252e1f0c952804716ee0c141578075113e197c34c857503ee5bc486d407581fa186c10189f504fa016619b812d2d85011e03783550252003400a8023006202743cf83af00021a1c17d864d019a0cdc1af8bc10496300431196f100ea0a44023403180de00341308023075e00540a092970f864a9402c807d07ba00c203ec2fb292901660068023075e005402c800080df008c07d8015000200340378023001a00d6030803480eb47848018acf22cd01be05682e9049e004a023cfcd21422b3c829402380463564006804703de06445bb800b0e86015e43682d900ee0d54045801313062d82023c0231ab2006c00a8001001a015c145829703ae11740378067025e130c9d180471f9241fc0548b83076e17f46ea406f804637246ac801b020252ac0e181f280cf0cb418e805500162492018d6f100cd008e00680310045019e0068b77032200540008201056615d41aa8129060a142411d82af03ee0c648c5403180620254130800d05f6019c314879f09321aac3269499026e4a5c3e1830300260b6403a801501b22084461881d11760bec0068191026604d403b81cd040e0cdc0538d9f0086041cbe184c11146072c11c86bd0b521c045b289610309019e01883a5002a0004006806f00c7337c02cd6f1056500c6018800d074a10a400a89870d6a52ac9b8805900d207140698757124e205c30a828313b5016635a898700020cac18e836d0b1e038c0768b4880630054006807700165bc401893a700aa4e52023cbb121f9005600a800d0602011c056808d01220bf40098b770e8e0bcc16c807707a6001e003805880b701dc16c82fd00260c045bb874700b1001e06a80071782060c47d405997ee229a023c01506020034011c00b16bd005600a8329004603ec00681c5294e00d4b93401580460f6400a4043856e07aa00ac023001a0ca401a8289074a0ebc07d83d305de1f0c95e808d0512030c2008ed5002a4ebc2f24015802a4bec34a8204802b0054102402380460e9401bcd450652035c02b402380d2003414483a505de1f2c418832900ee04a4065893900ce0b5400580d70031005621b9064801b) (ReplayFast.packedGroup 6 0xbf4006830116ee06443a182fd026a002c00982f305b2342440f8805000e015c59d81e72622544c5b1400785fa001c045805a800f0bf41808b770252004c1798c11011a02440c8874300ee0b64003400d80020cc40009293025208ec004830116ee002c17982d9054a0aac199800d001e5c845bc802b09922dca007c2d90026036441088c3103e2014094823b03221d2ca238917022e2cf4a8381e700ba15841264009800600040048301001601dc16c82a50556021419883290d4e08ec00980d9103e208c3eb879d044608ac0f3808b003e008c00182a5001e4484821898d2201008e00180c5089e4efc894400f8d1a01dc18082d906660bc4007401f80060d0c00f8fef02624534883904921e644d4abe80f3007a0d8c02f86c31195007e00180231fd2007c7f8402380060d0c0e78029003e43bc821912f220213d401140298006073c87a80c5089e44dc079803d06c6017c0a2401f80ee1a341ec80118f5e320c0da9350801f32a44c18824801b000c7818f4b0f763d247a38f371e321f8c79a400980020cc41948333001a004c04282ab054a0bcc180800902ca000c2a8858d08ca119ca7e8451098241ec27e8deb011e37cc11780aa8013511c16c80d9103e1f5c949823b037a071409c8123003e0f7c018800f02ae000c353915521e20264004400d86024da4a2382d906620ca400980d9103e1f5c41183210666021415582a5005626d4006816500d2000c1988329002603644118843103e1f5c19983cb018600440b4893903ce089401c94670982597c014403981621604660400d8602002ca2382f304760b640de81c50272045c091801f0062003c0068869186a036c283400d801a00c600192931e06088c7a48f371e323cd479e81cf0047017c07983630289007e6089260801b0dfc00781c50272045c94988e91236025c1f0800c801f000c7e28ff11fbe3fb4ac58fe8801b000c35383cb083600340be800922a9003642b80db0a0e0294a0a8c3a8013000c1129157220a411c878810f2265000e01180090002003494982ab001e006c0a081e50f864ae41aa81290476000c00f893900623e2c1d780ca80630034018821100a1007e007801f0012000417a801b06aa0164094401f80120004007801b00060aac0069293028207943e192b906aa04a411d800b1c1604fc7c580310422014412382490b7e006c000800d05e6245c98d801f1b1a066a007c3550252000c11d80090002003494982ab053207943e192b90602002c024800900020c04005800306aa04a411d800d25260aac14c81e50f864ae403e82f31822092412381e705b20cc400980d9103e20141998039038a4da409c87070e62045c292804b083600340e28139022e13dc0098001066200ac0d89293053207943e488cf0f961e443e192b901b2208c19d837f123623a41fb814d012e125c0078f11015e011c026933b1ed9011e10f80db01e24302007c001066200ac0069293053207943e192b900fa079c3e488cf0f96221c265800f043e011c02687a126763c72007c00d25260a640f287cb10e21f0c3fa80010662004c06c881f100a003c5f0812b0dce124424a84b5240a544c31587f8809731e4a838c148073004c18082f305b20aac0b2806902d20034061936903ce03644118843103e2014b2f80290982115ca33932b085900a61f0802b08c610e43b880290ada19ac4c9946724ba32da014c77129be06642d884b11329005e19b94791af201aa004c01700361e5c0044017802e000c0398629001e0034a239369005219349d8803901a60334034403986aa04a4009828905b2003c006833713b6367c35d8727049a304403183df18f608fc4514029801a000c0398017288e01bc025862906aa04a400981d905120b64007830511a24f44092947903da0b240ff8711030e08846cf93c70d76264c45191ff0ca24fe42c08cc8802f000c144807308b6153c1aa812903b6003c006845d288e4da487f8025010e0054182864d066e264c36a8f5b23fe47dc2b7821f04e625c41488f7c802b0d54092947903da077416486d50e21000e0c882d9001a000c00d879700760504004800103c60bcc18082fd0f86002c009812902420c8495c8d0904763b5440f881b005200c2004c355025208ec00a4003801a0024001800105e60c0417e800b02522d7c1ef8c11002d00a6402804e802f0034a23824d1272178400881c500e1000e1448017001a0d5400188d1019a04da001c355001a012c01c9369001e00a401281c5037a246c9a5800316bd00a61aa800d00d2030c1ef839f18220bec2f240098012000415580090002003417e8331025208ec0c8830116ee1d0c009800b05e60b6414c81df06421f0c3e48d092572233c40f881b100a013c02687bb114e5e4c0148f6f1ee6139c78e400980c20024144800d26d2116c16c800f001a117487f8087004a4ef2004c19105b2003c00685311c460a6405a961306aa17a4b5387ad2b320f3423980131c961f0c004818a80fb003403e4051801a13cc8c7933b1fed013e05e833b16ee566444d804f00a206d4a83837b166e051c55e407d94524e7c99d895a802b003c00a82b308e614c4227829302b63f22037c00f298e087c0374073801e0034711821f2c250136007800d052a3efc7978f812afa3ee2023c00f001a3c5c7808f072afa3c3a01cc001009a))) (q (ReplayFast.packedGroup 6 0x3fd2003c0010012002c705807700060014003400d8002002c0e880091c1601dc001800508523724003832b065a13ac18e8053016e070c0208aeb183225544d58d2b0b3e06cc0b780bf080d001e02381fb000d0026002813c8007000c002803e800701ec084810d0006001400080930026002c7198c7b004a05c4483816a8007001401f807b03f600144ee8001005a071403d8dc9027a00e40218077006e000c0038b830d6a4dc43ab84dd0079001e00c801d002a33340114005800e1e7c00081551c160e3c00d803502420bec002809527da2a8404580172ab62d6a002c0070f3e0004705838f02aa006c01d82fb0242000401a800d1ba6013c019400180020f740024001827a0d5400283dd000a0484002801b001200ec00083af001b1e5c00d800e801300047b18125122e0adc002879700360ebc0fd803b003e00c413182d90026056440f87ff002220844619447005e17143cb82d9003615cc2338cbd09820bc447e85f1019e18cc041400180020424002801b02a21e5c233800909fa006c3cb81510012047c2328467005607ec6f2800d00920024061400d83da4c6c0cc802102950026a2381c5037a36cc8b54005801a015c004805b000a011402c806100aa0134020859f051a009c10b802880b7002409e405980f6003202bc0b700190006180800080a70a240334037806e0002028c2890145013e14482b0809b0a241b6402d80da00b2025c28913b5012649c802c808f0a249ca4043830600b2020c23b2a79000e0018bfc807b19140004039a94e000201ac2d3000100ce001962080630a24284402f849a00b2015c2f3000100a60019104804f000c86640258006445a011c0031fc100760019118802b000c872401180060a7a006c00d000e01140088001002a004c1738034802b0044000800d000e011417480128023001c0068129017200141548011008a0ccc1988013056e05cc411879d011a01dc1e9801512724e8c021808926a20b9200ac01306620adc0f393af0bca000c0b9881f0fae0bb411394eb28ce00e2008c045038a529cb93400d827a001e004800d000e000c00582fb03de2ff4608830300c9001e004813706aa00540068009000e004417d8289025204cc09a80170d56081c032401783de0984007c2fb001d0046001800d000e0a24182800903a2004c3a582d9069e207c3eb8c7b025204cc03b8011002e079c1118b5e8023000c0e880130e960b641a788230f3a207c3ff80770512098c284829f011618cc008401580120102006c355001200340698068801f0a24232922d003d0036001800d05b2004c06c881d1176207c3ff81290012001c14493690b1a07440078629053e098c00a864d187a300463d83370d761b6c9b784c1004a13e200ac62903a2511c9b482d90026036440e88bb02524f441828125002a51e432a81ed18f60cdc4ed811f25ea1aec27c936e801f000c006858d252600240038289003e11940b18052801b000c16c801301b2207c3ff8009000e0a249b4800d0c52117414f8263004a01a2006d44726d200240038289001e0324013800d0039003e9e8806880130d540048091026a18ec0038289001e022c011812d1201008e0018009000e0a2400780910266004c03b82d901b2207c3ff80290c520a7c131802305f6026a011c00305b2004c06c881f0ffe18a414f8263104622543eb812905120c1444f951928f2005c740872d0cfa02cc4fa855b0caa1bf40198bad08a60f8422d80230412238c0bd822b0b0203bc07c802f00f100a6048813502520ebc1ec828904c21194405801e801f04d431d8129078e091c5eb809d178203441af833718fa0f64233400980120cac007401d803a04a2007c0070512002401481bb0272030431d98151cc625a448d800f019a494c08c400f81820a24a2381bb02720494191807502ce003c29884731c7e0acc14481bb0272398c06488d0805306ec09c81250c764c6c18280c921fd007e0018289038e0acc2988473003e234c36f8829066e4ae4b0e4023800645348fb90431fd2448490d90ee803f0acc29896c108e5003e00181d31fd100261aa800f001204a4a23801d987a0932007c00705124f4409480091272030a004c35503da00240078023003e1a94600845d0e220f7c36c856f0039008e99f80c907bd007e001812904760ebc003853108e6071c99d87e51062234c06482b2801f07b400480070512142418293d1059231f49e34009800e002400182670d0e0b641aa801301b2207c3ff83af05125f0c17d936918220f7c006862908b60a7c075914922620dbc8a2400d86aa46144ed89af08c500260018355000e0a2418282c9055e142416c801301b2207c3ff881b0252091c11d833b03da0ebc9e8929326d2007c0bb80090c521c4400a8187053e0a8c1838d9f0dda153c2e786bb0ca23d1400791508013388c298800d0011007e0018355000e0a249b4929327a20c1416482af0a120b6400980d9103e1ffc3eb881b0252091c11d833b03da079c1d78223044a00343148711002a061c14f82a3060e1bb429a854f05e21aec007832f22a60d14893400f81e6003c6cc88290fea09e4289860f01423d42007c0030886448c9fe90e6801b000c1d781c70a6211cc99d87e5107620c446982b30796389cafa84010185002600192931e963c647818f3702263d12003c0010012) (q (ReplayFast.packedGroup 1 0xc0028001012a002c30b855b0eae034cbd180ed2956058402883ff03f600bc0ce804a801700040344007800200342ad800b00060014003831d00aa) (ReplayFast.packedGroup 0 0x9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37920 : (runProg 6 (evenMask 217) (s37920,get4 s37920 0) p37920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z6959 u70 70),(R u1 Z3 1)⟩,⟨Z961,(R (R Z4607 u38 38) u102 102),(R Z7628 u118 118),Z961⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6260,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z163 u12 12),Z3742,(R Z7103 u74 74),(R Z163 u12 12)⟩,⟨Z1283,Z4858,(R Z7811 u108 108),Z1283⟩,⟨(R Z2237 u108 108),Z5764,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6566,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7222 u82 82) u108 108),(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),Z5156,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2479 u40 40),Z5915,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3232 63),(R (R Z6713 u70 70) u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4385 u38 38) u102 102),Z7339,(R u15 Z730 15)⟩,⟨(R u106 Z1758 106),(R Z5299 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,(R (R Z6112 u74 74) u85 85),Z2665,Z2665⟩,⟨Z3351,(R Z6816 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,(R (R Z6996 u70 70) u108 108),(R u65 Z25 65)⟩,⟨Z990,Z4688,Z7659,Z990⟩,⟨(R u104 Z2064 104),(R (R Z5622 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2955 113),(R Z6312 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R Z7134 u74 74),(R u1 Z213 1)⟩,⟨(R Z1311 u30 30),Z4890,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2318,(R (R Z5790 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3097,Z6599,Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4034,(R (R Z7252 u82 82) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5192,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6010 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z6736 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4427,(R Z7395 u118 118),(R u79 Z750 79)⟩,⟨Z1799,(R (R Z5434 u38 38) u102 102),Z1799,Z1799⟩,⟨(R Z2698 u84 84),(R (R Z6151 u74 74) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3412,(R Z6851 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7047 u74 74) u82 82),(R u1 Z42 1)⟩,⟨Z1145,(R (R Z4759 u38 38) u102 102),Z7684,Z1145⟩,⟨Z2102,(R (R Z5677 u38 38) u102 102),Z2102,Z2102⟩,⟨Z2992,Z6445,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z318 15),Z3828,(R Z7167 u74 74),(R u15 Z318 15)⟩,⟨Z1369,(R Z5063 u84 84),Z1369,Z1369⟩,⟨Z2348,(R (R Z5812 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4174,(R Z7271 u82 82),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z6758 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4480 u38 38) u102 102),(R Z7447 u85 85),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1834,Z5509,Z1834,Z1834⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6184 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3467,Z6882,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z113,Z3704,(R (R Z7066 u74 74) u118 118),Z113⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4804 u38 38) u102 102),(R (R Z7761 u108 108) u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5730,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3019 63),Z6539,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3863,(R Z7187 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1399,Z5116,Z1399,Z1399⟩,⟨(R u106 Z2393 106),Z5859,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3182,(R Z6687 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),(R Z4235 u84 84),(R Z7304 u85 85),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5269 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3316,Z6778,Z3316,Z3316⟩⟩,⟨⟨(R Z887 u22 22),Z4546,Z7594,(R Z887 u22 22)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3521,(R (R Z6905 u70 70) u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z6970 u70 70),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),(R (R Z4613 u38 38) u102 102),(R Z7632 u118 118),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),(R (R Z5599 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6276 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3749,(R Z7108 u74 74),(R Z167 u12 12)⟩,⟨Z1288,Z4866,(R Z7847 u108 108),Z1288⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨Z3073,Z6572,Z3073,Z3073⟩⟩,⟨⟨Z465,Z3923,(R Z7226 u82 82),Z465⟩,⟨Z1464,(R (R Z5161 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z5958 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3236 63),(R Z6719 u70 70),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4398,Z7353,(R u15 Z735 15)⟩,⟨Z1771,(R Z5307 u84 84),Z1771,Z1771⟩,⟨Z2669,(R Z6123 u74 74),Z2669,Z2669⟩,⟨Z3372,(R Z6824 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7006 u70 70),(R u65 Z29 65)⟩,⟨(R Z995 u24 24),Z4696,(R Z7665 u118 118),(R Z995 u24 24)⟩,⟨(R u104 Z2075 104),Z5649,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2965,(R Z6335 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z249,Z3794,(R (R Z7140 u74 74) u108 108),Z249⟩,⟨(R u94 Z1321 94),Z4896,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2328,(R (R Z5794 u38 38) u102 102),Z2328,Z2328⟩,⟨Z3108,(R Z6612 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4124 u84 84),(R Z7256 u82 82),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5222 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),(R (R Z6743 u74 74) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4438,(R Z7420 u85 85),(R u79 Z754 79)⟩,⟨Z1814,(R (R Z5464 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u49 Z2705 49),(R Z6158 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3418,Z6855,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R (R Z7051 u74 74) u82 82) u118 118),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),(R Z4769 u84 84),Z7733,(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),Z5711,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2998,Z6456,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R (R Z7172 u74 74) u118 118),(R u79 Z334 79)⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨Z2364,(R (R Z5816 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R Z6667 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,(R (R Z7283 u82 82) u108 108),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5248 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6040 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4504,(R (R Z7480 u85 85) u108 108),(R u79 Z794 79)⟩,⟨(R Z1844 u40 40),Z5521,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u63 Z2811 63),(R Z6196 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3493,(R (R Z6888 u70 70) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3725,(R (R Z7072 u74 74) u85 85),(R u65 Z118 65)⟩,⟨Z1239,Z4821,Z7767,Z1239⟩,⟨Z2189,Z5747,Z2189,Z2189⟩,⟨(R u63 Z3030 63),Z6548,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3873,(R (R Z7193 u82 82) u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,Z6692,Z3198,Z3198⟩⟩,⟨⟨Z676,(R Z4251 u84 84),Z7323,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5275 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6088 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,(R Z6785 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z922,Z4565,Z7602,Z922⟩,⟨(R Z1893 u38 38),(R (R Z5554 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,(R Z6231 u82 82),Z2860,Z2860⟩,⟨Z3536,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z6976 u70 70),(R u1 Z16 1)⟩,⟨Z973,(R (R Z4620 u38 38) u102 102),(R Z7647 u108 108),Z973⟩,⟨(R u104 Z2009 104),Z5606,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),(R Z6286 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3760,(R (R Z7113 u74 74) u108 108),(R u76 Z182 76)⟩,⟨Z1296,(R (R Z4872 u38 38) u102 102),Z1296,Z1296⟩,⟨(R (R Z2264 u12 12) u42 42),Z5780,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3087,(R Z6584 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z3984 u84 84),(R Z7232 u82 82),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1471 u30 30),Z5169,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2515 49),(R Z5964 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3240 63),(R Z6727 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4406,Z7361,(R u79 Z742 79)⟩,⟨Z1784,(R Z5311 u84 84),Z1784,Z1784⟩,⟨Z2681,(R Z6132 u74 74),Z2681,Z2681⟩,⟨Z3378,Z6839,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7035 u70 70),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z4714,(R Z7676 u118 118),(R Z1044 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5660,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2976,Z6412,Z2976,Z2976⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3810,(R Z7146 u74 74),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,Z4900,Z1343,Z1343⟩,⟨Z2338,(R (R Z5804 u38 38) u102 102),Z2338,Z2338⟩,⟨(R Z3118 u108 108),Z6620,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4142,(R Z7261 u82 82),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5231 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2538 113),(R Z6023 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),(R Z6747 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4454,(R Z7428 u85 85),(R u15 Z761 15)⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z6871,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R Z7056 u74 74),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4774 u84 84),Z7742,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2115 106),(R (R Z5717 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,(R Z6474 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7178 u82 82),(R u79 Z343 79)⟩,⟨Z1389,(R Z5072 u84 84),Z1389,Z1389⟩,⟨(R u106 Z2375 106),Z5826,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3154 127),(R Z6675 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4212 u84 84),(R Z7287 u82 82),(R u15 Z634 15)⟩,⟨(R Z1629 u30 30),(R Z5260 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6062 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3292 127),Z6767,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4518 u38 38) u102 102),Z7572,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),Z5534,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2826 63),(R Z6211 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3500,(R (R Z6895 u70 70) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R (R Z7079 u74 74) u85 85),(R u65 Z129 65)⟩,⟨Z1248,Z4833,(R Z7787 u108 108),Z1248⟩,⟨Z2198,(R (R Z5755 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z6555,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3877,(R (R Z7199 u82 82) u85 85),(R u1 Z411 1)⟩,⟨Z1416,Z5144,Z1416,Z1416⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5869,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3202 u30 30),(R Z6702 u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),Z4340,Z7329,(R Z694 u30 30)⟩,⟨Z1712,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1712,Z1712⟩,⟨Z2645,(R Z6098 u70 70),Z2645,Z2645⟩,⟨Z3324,(R (R Z6791 u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z927,(R (R Z4590 u38 38) u102 102),Z7611,Z927⟩,⟨Z1912,(R (R Z5558 u38 38) u102 102),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z6242,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3542,(R (R Z6916 u70 70) u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z6980 u70 70) u118 118),(R u65 Z21 65)⟩,⟨Z980,Z4676,Z7651,Z980⟩,⟨Z2029,Z5613,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6292,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R Z7117 u74 74),(R u1 Z200 1)⟩,⟨Z1303,Z4877,Z1303,Z1303⟩,⟨Z2300,Z5784,Z2300,Z2300⟩,⟨Z3093,Z6591,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4014 u38 38) u102 102),(R (R Z7236 u82 82) u118 118),(R u15 Z524 15)⟩,⟨Z1492,Z5185,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z5995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R (R Z6731 u74 74) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4418,Z7385,(R u79 Z746 79)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨Z2694,(R Z6140 u74 74),Z2694,Z2694⟩,⟨Z3394,(R Z6846 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z7041 u74 74) u82 82),(R u1 Z38 1)⟩,⟨Z1049,Z4728,(R (R Z7680 u108 108) u118 118),Z1049⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R Z2988 u42 42),(R Z6432 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R (R Z7163 u74 74) u108 108),(R u15 Z308 15)⟩,⟨Z1362,(R Z5058 u84 84),Z1362,Z1362⟩,⟨Z2343,(R (R Z5808 u38 38) u102 102),Z2343,Z2343⟩,⟨(R Z3123 u108 108),(R Z6654 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z4156 u38 38) u102 102),(R Z7266 u82 82),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1553,(R Z5236 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6028,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z6752 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),Z4466,(R (R Z7432 u85 85) u118 118),(R u15 Z768 15)⟩,⟨Z1827,(R (R Z5478 u38 38) u102 102),Z1827,Z1827⟩,⟨Z2764,(R Z6172 u82 82),Z2764,Z2764⟩,⟨Z3460,(R (R Z6876 u108 108) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R Z7062 u74 74),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4779 u84 84),Z7756,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2168 106),(R (R Z5722 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),Z6491,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,Z3859,(R (R Z7183 u82 82) u108 108),Z353⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨(R u106 Z2381 106),Z5853,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),(R Z6680 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4220 u38 38) u84 84) u102 102),(R (R Z7292 u82 82) u118 118),(R u79 Z648 79)⟩,⟨(R u94 Z1645 94),(R Z5265 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2607 49),(R Z6068 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3297 127),(R Z6774 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z878,Z4530,Z7577,Z878⟩,⟨(R u104 Z1857 104),Z5539,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2841 127),(R (R Z6216 u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3512,(R (R Z6900 u70 70) u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z147,Z3737,(R Z7098 u74 74),Z147⟩,⟨Z1261,Z4853,Z7791,Z1261⟩,⟨Z2215,(R (R Z5759 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u127 Z3051 127),Z6560,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7217 u82 82),(R u1 Z424 1)⟩,⟨Z1427,Z5152,Z1427,Z1427⟩,⟨(R Z2475 u40 40),(R Z5882 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u94 Z3216 94),Z6707,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4377,Z7334,(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1736 u42 42),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2654,(R (R Z6104 u74 74) u82 82),Z2654,Z2654⟩,⟨Z3328,Z6812,Z3328,Z3328⟩⟩,⟨⟨Z940,(R (R Z4603 u38 38) u102 102),(R Z7624 u108 108),Z940⟩,⟨(R Z1919 u102 102),Z5573,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6248,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3560,(R Z6928 u70 70),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z6961 u70 70),(R u1 Z4 1)⟩,⟨Z962,(R (R Z4608 u38 38) u102 102),Z7629,Z962⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨Z164,Z3745,(R Z7104 u74 74),Z164⟩,⟨Z1285,(R (R Z4859 u38 38) u102 102),(R Z7834 u108 108),Z1285⟩,⟨(R Z2238 u108 108),Z5766,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z6567,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7223 u82 82),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),(R (R Z5157 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2494 104),(R Z5935 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3233 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4386 u38 38) u102 102),Z7340,(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z5301 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2666,(R Z6119 u74 74),Z2666,Z2666⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z6998 u70 70),(R u65 Z26 65)⟩,⟨(R Z991 u24 24),Z4690,Z7661,(R Z991 u24 24)⟩,⟨(R u104 Z2065 104),(R (R Z5623 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),(R Z6316 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R (R Z7135 u74 74) u118 118),(R u65 Z233 65)⟩,⟨(R Z1314 u30 30),Z4891,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2319,(R (R Z5791 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3099,Z6600,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4036,(R Z7253 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5211 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2529 113),(R Z6011 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z6738 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4430,Z7396,(R u79 Z751 79)⟩,⟨Z1808,(R (R Z5445 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2699 u84 84),(R (R Z6152 u74 74) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3413,Z6852,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R (R (R Z7048 u74 74) u82 82) u108 108),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),Z4764,(R Z7685 u118 118),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),Z5698,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2994 106),Z6448,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R (R Z7168 u74 74) u118 118),(R u15 Z320 15)⟩,⟨Z1370,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1370,Z1370⟩,⟨Z2351,(R (R Z5813 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u63 Z3136 63),Z6662,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4180,(R (R Z7278 u82 82) u108 108),Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5245 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R (R Z6759 u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4492,(R (R Z7448 u85 85) u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6185 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3488,(R Z6883 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z7067 u74 74),(R u65 Z115 65)⟩,⟨Z1235,Z4812,(R Z7762 u108 108),Z1235⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5739,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3023 63),Z6540,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3864,(R (R Z7189 u82 82) u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,Z5117,Z1401,Z1401⟩,⟨(R Z2398 u102 102),Z5860,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3185,(R Z6688 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),(R Z4238 u84 84),(R Z7306 u85 85),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5271 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R Z6780 u85 85),Z3317,Z3317⟩⟩,⟨⟨Z888,Z4550,(R Z7595 u118 118),Z888⟩,⟨Z1885,Z5548,Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R (R Z6227 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3522,(R (R Z6907 u70 70) u82 82),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z6972 u70 70),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R (R Z4614 u38 38) u102 102),Z7643,(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),Z5600,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6280,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3756,(R Z7109 u74 74),(R u76 Z172 76)⟩,⟨Z1290,(R (R Z4868 u38 38) u102 102),(R (R Z7848 u108 108) u118 118),Z1290⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨Z3079,Z6579,Z3079,Z3079⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z3939 u38 38) u102 102),(R Z7228 u82 82),(R Z480 u12 12)⟩,⟨Z1465,(R (R Z5162 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2510 49),(R Z5959 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z6721 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4400,(R Z7357 u108 108),(R u15 Z737 15)⟩,⟨Z1772,(R Z5308 u84 84),Z1772,Z1772⟩,⟨Z2670,(R Z6124 u74 74),Z2670,Z2670⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7028 u70 70) u108 108),(R u65 Z30 65)⟩,⟨(R Z996 u24 24),Z4708,Z7666,(R Z996 u24 24)⟩,⟨(R u104 Z2076 104),Z5653,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2966,(R Z6336 u85 85),Z2966,Z2966⟩⟩,⟨⟨Z258,Z3797,(R Z7141 u74 74),Z258⟩,⟨(R u94 Z1327 94),Z4897,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2329,(R (R Z5795 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3110,Z6615,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4134,(R Z7257 u82 82),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5224 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2533 113),Z6018,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R Z6744 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4448,(R Z7422 u85 85),(R u79 Z757 79)⟩,⟨Z1815,Z5465,Z1815,Z1815⟩,⟨(R u49 Z2706 49),(R Z6159 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,Z6860,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z3666,(R (R Z7052 u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R u88 Z1165 88),(R Z4771 u84 84),(R Z7736 u108 108),(R u88 Z1165 88)⟩,⟨(R u106 Z2110 106),Z5712,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3001 106),Z6460,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3842,(R (R Z7173 u82 82) u85 85),(R u79 Z335 79)⟩,⟨Z1381,(R Z5069 u84 84),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),Z5823,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z6670,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4197 u84 84),(R (R Z7284 u82 82) u108 108),(R u15 Z630 15)⟩,⟨Z1606,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2569 113),(R Z6050 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),(R Z6763 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z811,Z4506,(R (R Z7482 u85 85) u108 108),Z811⟩,⟨(R u104 Z1845 104),(R (R Z5523 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),(R Z6198 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3495,(R (R Z6889 u70 70) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R Z7073 u74 74) u85 85),(R u65 Z126 65)⟩,⟨Z1241,Z4827,(R Z7768 u118 118),Z1241⟩,⟨Z2191,Z5750,Z2191,Z2191⟩,⟨(R u63 Z3031 63),(R Z6549 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3874,(R (R Z7194 u82 82) u85 85),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5866,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3199 u30 30),(R Z6695 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z678,(R Z4252 u84 84),Z7326,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6091 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3321,(R (R Z6788 u85 85) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z924,Z4566,Z7604,Z924⟩,⟨(R Z1894 u38 38),(R (R Z5555 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,(R Z6232 u82 82),Z2870,Z2870⟩,⟨Z3538,(R (R Z6913 u70 70) u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z6977 u70 70) u108 108),(R u1 Z18 1)⟩,⟨Z974,Z4636,Z7648,Z974⟩,⟨(R u104 Z2010 104),Z5607,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R Z6288 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3761,(R Z7114 u74 74),(R u76 Z185 76)⟩,⟨Z1297,(R (R Z4873 u38 38) u102 102),Z1297,Z1297⟩,⟨(R (R Z2266 u12 12) u42 42),Z5781,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3088,Z6587,Z3088,Z3088⟩⟩,⟨⟨(R Z484 u42 42),Z3994,(R (R Z7233 u82 82) u108 108),(R Z484 u42 42)⟩,⟨(R u94 Z1479 94),Z5179,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),Z5968,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R Z6728 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4408,Z7364,(R u79 Z743 79)⟩,⟨Z1785,(R Z5312 u84 84),Z1785,Z1785⟩,⟨Z2684,(R Z6135 u74 74),Z2684,Z2684⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z7037 u74 74) u82 82),Z35⟩,⟨(R Z1045 u22 22),Z4718,Z7677,(R Z1045 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5662,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨Z300,Z3813,(R (R Z7147 u74 74) u108 108),Z300⟩,⟨Z1355,Z4901,Z1355,Z1355⟩,⟨Z2339,(R (R Z5805 u38 38) u102 102),Z2339,Z2339⟩,⟨(R Z3120 u108 108),(R Z6623 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),Z4146,(R Z7262 u82 82),(R u76 Z599 76)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5232 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2540 113),Z6025,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),(R Z6748 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R (R Z7429 u85 85) u108 108),(R u15 Z762 15)⟩,⟨Z1821,(R (R Z5473 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R Z6166 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3455,Z6873,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R Z7058 u74 74),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7743 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2116 106),(R (R Z5719 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),(R Z6476 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R Z7179 u82 82),(R u79 Z344 79)⟩,⟨Z1390,Z5088,Z1390,Z1390⟩,⟨Z2377,Z5828,Z2377,Z2377⟩,⟨(R u127 Z3162 127),(R Z6676 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4214 u84 84),(R (R Z7288 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5262 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,(R Z6063 u70 70),Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z6769,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4519 u38 38) u102 102),(R Z7573 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),Z5536,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2834 127),(R Z6212 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3506,(R (R (R Z6896 u70 70) u74 74) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,(R (R Z7081 u74 74) u85 85),(R u65 Z130 65)⟩,⟨Z1254,Z4836,(R Z7788 u108 108),Z1254⟩,⟨Z2199,(R (R Z5756 u38 38) u102 102),Z2199,Z2199⟩,⟨(R u127 Z3045 127),Z6556,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R (R (R Z7200 u82 82) u85 85) u118 118),(R u1 Z414 1)⟩,⟨(R u76 Z1423 76),(R (R Z5148 u38 38) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5870,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3203 u30 30),(R Z6703 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),Z4356,(R Z7330 u118 118),(R Z695 u30 30)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5281 u38 38) u84 84) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2647,(R Z6099 u70 70),Z2647,Z2647⟩,⟨Z3325,(R Z6792 u85 85),Z3325,Z3325⟩⟩,⟨⟨Z934,(R (R Z4592 u38 38) u102 102),(R Z7618 u108 108),Z934⟩,⟨Z1913,Z5560,Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u40 40),Z6243,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3543,(R Z6919 u70 70),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z6981 u70 70),(R u65 Z22 65)⟩,⟨Z984,Z4678,Z7652,Z984⟩,⟨(R u104 Z2061 104),Z5615,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2947 113),(R Z6301 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7128 u74 74),(R u1 Z201 1)⟩,⟨Z1304,Z4878,Z1304,Z1304⟩,⟨Z2312,Z5785,Z2312,Z2312⟩,⟨Z3094,Z6592,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4016 u38 38) u102 102),(R Z7237 u82 82),(R u15 Z530 15)⟩,⟨(R Z1499 u85 85),Z5188,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z6732 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4420,(R Z7389 u108 108),(R u79 Z747 79)⟩,⟨Z1789,(R (R Z5422 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2695 u84 84),(R Z6147 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3395,Z6847,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7043 u74 74) u82 82),(R u1 Z39 1)⟩,⟨Z1129,Z4730,(R Z7681 u108 108),Z1129⟩,⟨Z2095,(R (R Z5672 u38 38) u102 102),Z2095,Z2095⟩,⟨(R Z2989 u42 42),Z6436,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R (R Z7164 u74 74) u108 108),(R u15 Z309 15)⟩,⟨Z1363,(R Z5059 u84 84),Z1363,Z1363⟩,⟨Z2344,(R (R Z5809 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3124,(R Z6655 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4168,(R (R Z7267 u82 82) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5237 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6030 u70 70) u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R Z6754 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4468,(R Z7433 u85 85),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1828,(R (R Z5479 u38 38) u102 102),Z1828,Z1828⟩,⟨(R Z2775 u22 22),(R (R Z6174 u82 82) u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3462,(R Z6877 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R (R Z7063 u74 74) u108 108),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4780 u84 84),Z7758,(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2170 106),(R (R Z5723 u38 38) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3011 106),Z6492,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z354,Z3860,(R Z7184 u82 82),Z354⟩,⟨Z1395,Z5105,Z1395,Z1395⟩,⟨(R u106 Z2386 106),Z5855,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4224 u84 84),(R Z7294 u85 85),(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5266 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2609 49),(R Z6071 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),Z6775,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z879,Z4534,Z7588,Z879⟩,⟨Z1860,(R (R Z5542 u38 38) u102 102),Z1860,Z1860⟩,⟨(R u127 Z2846 127),(R Z6219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3514,(R (R Z6901 u70 70) u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z153,Z3738,(R Z7099 u74 74),Z153⟩,⟨Z1265,Z4854,(R Z7794 u118 118),Z1265⟩,⟨Z2229,(R (R Z5760 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6562 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7218 u82 82),(R u1 Z426 1)⟩,⟨(R u76 Z1430 76),Z5153,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u40 40),(R Z5886 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u94 Z3219 94),Z6708,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4378,Z7335,(R u15 Z726 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5286 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2656,(R Z6106 u74 74),Z2656,Z2656⟩,⟨Z3342,(R Z6813 u108 108),Z3342,Z3342⟩⟩,⟨⟨Z941,(R (R Z4604 u38 38) u102 102),(R (R Z7625 u108 108) u118 118),Z941⟩,⟨(R Z1920 u102 102),Z5574,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2902 104),Z6254,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3561,(R Z6929 u70 70),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z6967 u70 70),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z4610 u38 38) u102 102),(R Z7630 u118 118),(R Z964 u84 84)⟩,⟨Z1990,Z5596,Z1990,Z1990⟩,⟨(R u49 Z2914 49),Z6270,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3746,(R (R Z7105 u74 74) u118 118),(R Z165 u12 12)⟩,⟨Z1286,Z4862,(R Z7843 u108 108),Z1286⟩,⟨(R Z2240 u108 108),Z5774,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z6568,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z3903,(R Z7224 u82 82),(R u65 Z452 65)⟩,⟨(R Z1442 u84 84),(R (R Z5159 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2495 104),(R Z5955 u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),(R Z6715 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4387 u38 38) u102 102),(R Z7341 u118 118),(R u15 Z732 15)⟩,⟨Z1765,(R Z5303 u84 84),Z1765,Z1765⟩,⟨Z2667,(R Z6120 u74 74),Z2667,Z2667⟩,⟨Z3357,Z6819,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7000 u70 70),(R u65 Z27 65)⟩,⟨(R Z992 u24 24),Z4692,(R Z7662 u108 108),(R Z992 u24 24)⟩,⟨(R u104 Z2073 104),(R (R Z5624 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2958 113),(R (R Z6330 u85 85) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R Z7136 u74 74),(R u65 Z238 65)⟩,⟨(R u94 Z1315 94),Z4893,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2326,(R (R Z5792 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3101,Z6607,Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4042,(R Z7254 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6012 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R Z6739 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4434 u38 38) u102 102),(R Z7397 u118 118),(R u79 Z752 79)⟩,⟨Z1812,Z5450,Z1812,Z1812⟩,⟨Z2700,(R Z6155 u74 74),Z2700,Z2700⟩,⟨Z3415,Z6853,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R (R Z7049 u74 74) u82 82),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z4765,Z7686,(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),Z5704,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2995,Z6454,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R (R Z7170 u74 74) u118 118),(R u79 Z328 79)⟩,⟨Z1371,(R Z5065 u84 84),Z1371,Z1371⟩,⟨Z2352,(R (R Z5814 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3137 63),Z6663,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4182,(R Z7279 u82 82),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5246 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6036 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z6760 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4494,(R Z7450 u85 85),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1841 u40 40),(R (R Z5512 u38 38) u102 102),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2806,(R Z6194 u82 82),Z2806,Z2806⟩,⟨Z3489,(R (R (R Z6884 u70 70) u74 74) u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7069 u74 74) u85 85),(R u65 Z116 65)⟩,⟨Z1236,Z4815,Z7763,Z1236⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5743,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6546,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3866,(R (R Z7190 u82 82) u85 85),(R u104 Z386 104)⟩,⟨Z1403,(R (R Z5118 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2401,Z5862,Z2401,Z2401⟩,⟨Z3188,Z6690,Z3188,Z3188⟩⟩,⟨⟨Z669,(R Z4240 u84 84),Z7320,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5272 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R Z6783 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4554 u38 38) u102 102),Z7596,(R Z889 u22 22)⟩,⟨Z1886,(R (R Z5551 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2855,(R (R Z6228 u82 82) u118 118),Z2855,Z2855⟩,⟨Z3524,(R (R Z6908 u70 70) u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R Z6973 u70 70),(R u1 Z11 1)⟩,⟨Z969,(R (R Z4616 u38 38) u102 102),Z7644,Z969⟩,⟨(R u104 Z2006 104),Z5604,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6282,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3758,(R Z7110 u74 74),(R u76 Z176 76)⟩,⟨Z1291,(R (R Z4870 u38 38) u102 102),Z7850,Z1291⟩,⟨Z2259,Z5778,Z2259,Z2259⟩,⟨Z3085,Z6580,Z3085,Z3085⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3967,(R Z7229 u82 82),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1469 u30 30),(R (R Z5163 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2511 49),(R Z5960 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z6722 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4402,Z7359,(R u15 Z739 15)⟩,⟨Z1782,(R Z5309 u84 84),Z1782,Z1782⟩,⟨Z2671,(R Z6130 u74 74),Z2671,Z2671⟩,⟨Z3375,(R Z6827 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7031 u70 70),(R u65 Z31 65)⟩,⟨Z1037,Z4710,(R Z7673 u108 108),Z1037⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5654 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2969,(R Z6338 u85 85),Z2969,Z2969⟩⟩,⟨⟨(R Z268 u22 22),Z3799,(R Z7142 u74 74),(R Z268 u22 22)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4898,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2330,(R (R Z5802 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3112,Z6616,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),Z4138,(R Z7259 u82 82),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5225 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2534 113),Z6019,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R Z6745 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4450,(R Z7424 u85 85),Z758⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6160 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3427,(R Z6861 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R (R Z7053 u74 74) u85 85),Z88⟩,⟨(R Z1181 u85 85),(R Z4772 u84 84),Z7738,(R Z1181 u85 85)⟩,⟨(R u106 Z2112 106),Z5714,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),Z6472,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3843,(R Z7175 u82 82),(R u79 Z340 79)⟩,⟨Z1382,(R Z5070 u84 84),Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),Z5824,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),Z6672,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4199 u84 84),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u15 Z631 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5258 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2570 113),(R Z6052 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),(R Z6764 u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4510,Z7568,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1847,Z5532,Z1847,Z1847⟩,⟨(R u63 Z2815 63),(R Z6200 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3496,(R (R Z6891 u70 70) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R (R Z7076 u74 74) u85 85),(R u65 Z127 65)⟩,⟨Z1242,Z4828,Z7773,Z1242⟩,⟨Z2192,Z5751,Z2192,Z2192⟩,⟨(R u63 Z3035 63),(R Z6551 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z3875,(R (R Z7196 u82 82) u85 85),Z406⟩,⟨Z1412,(R (R Z5129 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5867,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3200 u30 30),(R Z6696 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z682,(R (R Z4334 u38 38) u102 102),(R Z7327 u108 108),Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6092 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,(R Z6789 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z925,Z4574,(R Z7607 u108 108),Z925⟩,⟨(R Z1896 u38 38),(R (R Z5556 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6234 u85 85),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3539,(R (R Z6914 u70 70) u82 82),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z6978 u70 70),(R u65 Z19 65)⟩,⟨Z978,Z4642,Z7649,Z978⟩,⟨(R u104 Z2013 104),(R (R Z5608 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),Z6290,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,(R Z7115 u74 74),(R Z190 u84 84)⟩,⟨Z1298,(R (R Z4874 u38 38) u102 102),Z1298,Z1298⟩,⟨(R (R Z2268 u12 12) u42 42),Z5782,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3091,Z6588,Z3091,Z3091⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3998,(R Z7234 u82 82),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 Z1480 94),Z5181,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2521 49),Z5991,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3244 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4410,Z7367,(R u79 Z744 79)⟩,⟨Z1786,Z5418,Z1786,Z1786⟩,⟨Z2687,(R Z6136 u74 74),Z2687,Z2687⟩,⟨Z3392,(R Z6843 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R (R Z7038 u74 74) u82 82) u85 85),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z4720,(R Z7678 u108 108),(R Z1046 u22 22)⟩,⟨(R u104 Z2081 104),(R (R Z5663 u38 38) u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3814,(R Z7149 u74 74),(R u15 Z302 15)⟩,⟨Z1356,Z4902,Z1356,Z1356⟩,⟨Z2341,(R (R Z5806 u38 38) u102 102),Z2341,Z2341⟩,⟨(R Z3121 u108 108),Z6627,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4154 u38 38) u102 102),(R (R Z7263 u82 82) u118 118),(R u76 Z608 76)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5234 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2541,Z6026,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4458,(R Z7430 u85 85),(R u15 Z766 15)⟩,⟨Z1822,(R (R Z5476 u38 38) u102 102),Z1822,Z1822⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6168 u74 74),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3456,(R Z6874 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z7059 u74 74),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),(R Z4776 u84 84),Z7745,(R u88 Z1217 88)⟩,⟨Z2135,(R (R Z5720 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u106 Z3008 106),Z6477,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7180 u82 82),(R u79 Z346 79)⟩,⟨Z1392,(R (R Z5093 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2378,Z5829,Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z6678 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4216 u84 84),(R (R Z7290 u82 82) u118 118),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5263 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2597 49),(R Z6064 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z6770,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4520 u38 38) u102 102),Z7575,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u127 Z2837 127),(R (R Z6214 u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3508,(R (R Z6897 u70 70) u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R Z7095 u74 74),Z139⟩,⟨Z1259,Z4837,(R (R Z7789 u108 108) u118 118),Z1259⟩,⟨Z2203,(R (R Z5757 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6558,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R (R Z7201 u82 82) u85 85),(R u1 Z415 1)⟩,⟨Z1424,Z5149,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5871,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3210 94),(R Z6704 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4370,Z7331,(R u94 Z707 94)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5282 u38 38) u84 84) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2652,(R (R Z6102 u74 74) u82 82),Z2652,Z2652⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨Z936,(R (R Z4600 u38 38) u102 102),Z7622,Z936⟩,⟨Z1917,Z5562,Z1917,Z1917⟩,⟨(R u104 Z2891 104),Z6244,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3553,(R Z6920 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z6992 u70 70),(R u65 Z23 65)⟩,⟨Z985,Z4680,(R Z7655 u108 108),Z985⟩,⟨(R u104 Z2062 104),(R (R Z5620 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2952 113),(R Z6310 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R Z7131 u74 74),(R u1 Z206 1)⟩,⟨Z1308,Z4881,Z1308,Z1308⟩,⟨Z2313,Z5786,Z2313,Z2313⟩,⟨Z3095,(R Z6595 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),Z4020,(R Z7248 u82 82),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5190,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2526 113),Z5999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R (R Z6733 u74 74) u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4422,Z7392,(R u79 Z748 79)⟩,⟨Z1791,Z5423,Z1791,Z1791⟩,⟨(R Z2696 u84 84),(R Z6148 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3397,Z6848,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7044 u74 74) u82 82),(R u1 Z40 1)⟩,⟨Z1141,(R Z4751 u84 84),Z7682,Z1141⟩,⟨Z2096,(R (R Z5675 u38 38) u102 102),Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6438,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R (R (R Z7165 u74 74) u108 108) u118 118),(R u15 Z315 15)⟩,⟨Z1364,(R Z5060 u84 84),Z1364,Z1364⟩,⟨Z2345,(R (R Z5810 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z6656 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4170,(R Z7268 u82 82),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6031 u70 70) u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z6755 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4470,(R Z7444 u85 85),(R u79 Z786 79)⟩,⟨Z1832,(R (R Z5480 u38 38) u102 102),Z1832,Z1832⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6175 u82 82) u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3464,Z6878,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z7064 u74 74),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4782 u84 84),(R Z7759 u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2179 106),(R (R Z5724 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3013,Z6535,Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),Z3861,(R Z7185 u82 82),(R Z374 u24 24)⟩,⟨Z1396,(R (R Z5106 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u106 Z2387 106),Z5857,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3175,(R (R Z6683 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),(R Z4230 u84 84),(R Z7295 u85 85),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),(R Z5267 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),(R Z6078 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z6776,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4538,Z7591,(R Z885 u22 22)⟩,⟨(R u104 Z1863 104),Z5545,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),(R Z6220 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3515,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z160,Z3739,(R Z7101 u74 74),Z160⟩,⟨Z1273,Z4855,Z7795,Z1273⟩,⟨Z2230,Z5762,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6563 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7219 u82 82),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),Z5154,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2477,Z5890,Z2477,Z2477⟩,⟨(R u94 Z3222 94),(R Z6711 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4379,Z7337,(R u15 Z727 15)⟩,⟨(R u106 Z1752 106),(R Z5288 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,(R Z6108 u74 74),Z2660,Z2660⟩,⟨Z3345,Z6814,Z3345,Z3345⟩⟩,⟨⟨Z943,(R (R Z4605 u38 38) u102 102),(R Z7626 u108 108),Z943⟩,⟨(R Z1922 u102 102),Z5577,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2903 88),Z6255,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3563,(R Z6931 u70 70),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z6968 u70 70),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),(R (R Z4612 u38 38) u102 102),Z7631,(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),Z5598,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),Z6272,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3747,(R Z7106 u74 74),(R Z166 u12 12)⟩,⟨Z1287,Z4864,(R (R Z7846 u108 108) u118 118),Z1287⟩,⟨Z2247,Z5775,Z2247,Z2247⟩,⟨Z3071,Z6571,Z3071,Z3071⟩⟩,⟨⟨(R Z455 u74 74),Z3918,(R (R Z7225 u82 82) u118 118),(R Z455 u74 74)⟩,⟨Z1447,(R (R Z5160 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R Z5957 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),(R Z6718 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4388 u38 38) u102 102),Z7342,(R u15 Z734 15)⟩,⟨Z1770,(R Z5306 u84 84),Z1770,Z1770⟩,⟨Z2668,(R Z6121 u74 74),Z2668,Z2668⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7004 u70 70) u108 108),(R u65 Z28 65)⟩,⟨(R Z993 u24 24),Z4694,Z7664,(R Z993 u24 24)⟩,⟨(R u104 Z2074 104),Z5630,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2961,(R (R Z6332 u85 85) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3793,(R Z7137 u74 74),(R (R Z244 u70 70) u85 85)⟩,⟨Z1318,Z4895,Z1318,Z1318⟩,⟨Z2327,(R (R Z5793 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3106,(R Z6611 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4123 u84 84),(R (R Z7255 u82 82) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1536 94),(R Z5214 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2531 113),Z6015,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),(R Z6740 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4436 u38 38) u102 102),(R Z7411 u85 85),(R u79 Z753 79)⟩,⟨Z1813,(R (R Z5455 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u49 Z2701 49),(R Z6156 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,(R Z6854 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R (R Z7050 u74 74) u82 82),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),Z4766,(R Z7687 u118 118),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),(R (R Z5708 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2997 106),Z6455,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R Z7171 u74 74),(R u79 Z331 79)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨Z2358,(R (R Z5815 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3138 63),Z6664,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4186,(R Z7282 u82 82),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5247 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6038 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),(R Z6761 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4498,(R Z7452 u85 85),(R u79 Z793 79)⟩,⟨(R Z1843 u40 40),Z5518,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6195 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3491,(R (R Z6885 u70 70) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7070 u74 74) u85 85),(R u65 Z117 65)⟩,⟨Z1238,(R (R Z4817 u38 38) u102 102),(R Z7766 u118 118),Z1238⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5746,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6547,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3868,(R (R Z7192 u82 82) u85 85),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1405,Z5125,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5864,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z6691,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4244 u84 84),Z7322,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6087 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R Z6784 u85 85),Z3319,Z3319⟩⟩,⟨⟨Z917,(R (R Z4556 u38 38) u102 102),Z7599,Z917⟩,⟨(R Z1892 u38 38),(R (R Z5553 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6230 u82 82),Z2859,Z2859⟩,⟨Z3525,(R (R Z6911 u70 70) u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z6974 u70 70),(R u1 Z12 1)⟩,⟨Z972,(R (R Z4618 u38 38) u102 102),Z7646,Z972⟩,⟨(R u104 Z2007 104),Z5605,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6284,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3759,(R Z7112 u74 74),(R u76 Z178 76)⟩,⟨Z1292,(R (R Z4871 u38 38) u102 102),(R Z7852 u118 118),Z1292⟩,⟨(R Z2263 u42 42),Z5779,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3086,(R Z6583 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3980,(R Z7230 u82 82),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1470 u30 30),(R (R Z5164 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2514 49),(R Z5962 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R (R Z6726 u70 70) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4404,(R Z7360 u118 118),(R u15 Z741 15)⟩,⟨Z1783,(R Z5310 u84 84),Z1783,Z1783⟩,⟨Z2678,(R Z6131 u74 74),Z2678,Z2678⟩,⟨Z3376,Z6828,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R Z7034 u70 70) u118 118),(R u65 Z32 65)⟩,⟨Z1038,Z4712,Z7675,Z1038⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5659,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2972,Z6410,Z2972,Z2972⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3800,(R Z7144 u74 74),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,Z4899,Z1341,Z1341⟩,⟨Z2331,(R (R Z5803 u38 38) u102 102),Z2331,Z2331⟩,⟨Z3115,Z6619,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R (R Z7260 u82 82) u108 108),(R u79 Z556 79)⟩,⟨(R u94 Z1542 94),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2537 113),Z6020,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R (R Z6746 u74 74) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4452,(R Z7425 u85 85),(R u15 Z760 15)⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u49 Z2719 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,Z6862,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z7055 u74 74),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4773 u84 84),Z7740,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2113 106),Z5715,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),(R Z6473 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R Z7176 u82 82),(R u79 Z341 79)⟩,⟨Z1388,(R Z5071 u84 84),Z1388,Z1388⟩,⟨(R Z2371 u42 42),Z5825,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6674 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4211 u84 84),(R (R Z7286 u82 82) u108 108),(R u15 Z632 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5259 u38 38) u84 84) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6054 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6766,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4517 u38 38) u102 102),Z7569,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1848,(R (R Z5533 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u63 Z2824 63),(R Z6203 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3498,(R (R Z6892 u70 70) u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R (R (R Z7077 u74 74) u85 85) u108 108),(R u65 Z128 65)⟩,⟨Z1247,Z4832,Z7784,Z1247⟩,⟨Z2193,(R (R Z5753 u38 38) u102 102),Z2193,Z2193⟩,⟨(R u63 Z3036 63),(R Z6552 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R (R (R Z7197 u82 82) u85 85) u108 108),(R u1 Z408 1)⟩,⟨(R Z1415 u12 12),(R (R Z5139 u38 38) u102 102),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5868,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3201 u30 30),Z6700,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,(R (R Z4336 u38 38) u102 102),Z7328,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,(R Z6790 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z926,Z4582,Z7609,Z926⟩,⟨Z1911,(R (R Z5557 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6236 u85 85),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3540,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z6979 u70 70),(R u65 Z20 65)⟩,⟨Z979,Z4674,(R Z7650 u118 118),Z979⟩,⟨Z2019,Z5611,Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6291,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,Z3763,(R (R Z7116 u74 74) u118 118),Z194⟩,⟨Z1302,(R (R Z4875 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨Z3092,Z6590,Z3092,Z3092⟩⟩,⟨⟨Z512,Z4006,(R Z7235 u82 82),Z512⟩,⟨(R u94 Z1483 94),Z5184,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2522 49),Z5992,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3245 63),(R Z6730 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4412,Z7369,(R u79 Z745 79)⟩,⟨Z1787,Z5419,Z1787,Z1787⟩,⟨Z2690,(R Z6139 u74 74),Z2690,Z2690⟩,⟨Z3393,Z6845,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7040 u74 74) u82 82),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z4722,(R Z7679 u108 108),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5668,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2987,(R Z6430 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R Z7151 u74 74),(R u15 Z305 15)⟩,⟨Z1357,Z4903,Z1357,Z1357⟩,⟨Z2342,(R (R Z5807 u38 38) u102 102),Z2342,Z2342⟩,⟨(R Z3122 u108 108),Z6628,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4155 u38 38) u102 102),(R Z7264 u82 82),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u94 Z1549 94),(R Z5235 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2542 49),Z6027,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z6751 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4462,(R Z7431 u85 85),(R u15 Z767 15)⟩,⟨Z1826,(R (R Z5477 u38 38) u102 102),Z1826,Z1826⟩,⟨Z2755,(R Z6170 u82 82),Z2755,Z2755⟩,⟨Z3458,(R Z6875 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R Z7060 u74 74),(R u1 Z100 1)⟩,⟨(R u88 Z1218 88),(R Z4778 u84 84),(R Z7754 u108 108),(R u88 Z1218 88)⟩,⟨(R u106 Z2167 106),(R (R Z5721 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3009,Z6480,Z3009,Z3009⟩⟩,⟨⟨Z349,Z3858,(R Z7182 u82 82),Z349⟩,⟨Z1393,Z5102,Z1393,Z1393⟩,⟨(R u106 Z2380 106),Z5836,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),(R Z6679 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7291 u82 82),(R u79 Z647 79)⟩,⟨(R u94 Z1644 94),(R Z5264 u84 84),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2598 49),(R Z6067 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),Z6773,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,(R Z7576 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1856 104),Z5538,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2840 127),(R (R Z6215 u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3510,(R (R Z6898 u70 70) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R Z7097 u74 74),Z141⟩,⟨Z1260,(R (R Z4850 u38 38) u102 102),(R Z7790 u108 108),Z1260⟩,⟨Z2214,(R (R Z5758 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z6559,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3880,(R Z7215 u82 82),(R u1 Z420 1)⟩,⟨(R u76 Z1426 76),Z5151,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z5872,Z2454,Z2454⟩,⟨(R u94 Z3213 94),Z6706,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4374,Z7333,(R u94 Z713 94)⟩,⟨(R Z1735 u38 38),(R (R (R Z5283 u38 38) u84 84) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2653,(R (R Z6103 u74 74) u82 82),Z2653,Z2653⟩,⟨Z3327,Z6809,Z3327,Z3327⟩⟩,⟨⟨Z939,(R (R Z4602 u38 38) u102 102),(R Z7623 u108 108),Z939⟩,⟨(R Z1918 u102 102),Z5563,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),Z6246,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3557,(R Z6922 u70 70),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z6995 u70 70),(R u65 Z24 65)⟩,⟨Z986,Z4686,Z7657,Z986⟩,⟨(R u104 Z2063 104),(R (R Z5621 u38 38) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),(R Z6311 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R (R Z7132 u74 74) u108 108),(R u1 Z211 1)⟩,⟨(R Z1310 u30 30),Z4882,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2317,Z5788,Z2317,Z2317⟩,⟨Z3096,Z6598,Z3096,Z3096⟩⟩,⟨⟨(R Z536 u12 12),Z4026,(R Z7251 u82 82),(R Z536 u12 12)⟩,⟨(R u94 Z1529 94),Z5191,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z6735 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4426,(R Z7393 u118 118),(R u79 Z749 79)⟩,⟨Z1796,Z5428,Z1796,Z1796⟩,⟨(R Z2697 u84 84),(R (R Z6150 u74 74) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3399,Z6850,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R (R Z7045 u74 74) u82 82),(R u1 Z41 1)⟩,⟨Z1142,Z4757,(R Z7683 u118 118),Z1142⟩,⟨Z2099,(R (R Z5676 u38 38) u102 102),Z2099,Z2099⟩,⟨(R Z2991 u42 42),Z6440,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z3827,(R (R Z7166 u74 74) u108 108),(R u15 Z317 15)⟩,⟨Z1366,(R Z5062 u84 84),Z1366,Z1366⟩,⟨Z2347,(R (R Z5811 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6659,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4172,(R Z7269 u82 82),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5241 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6032 u70 70) u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z6756 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4478 u38 38) u102 102),(R Z7445 u85 85),(R u79 Z788 79)⟩,⟨Z1833,Z5484,Z1833,Z1833⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6176 u82 82) u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3465,(R Z6881 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7065 u74 74),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R Z4783 u84 84),(R Z7760 u108 108),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5726,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3862,(R (R Z7186 u82 82) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1398,Z5111,Z1398,Z1398⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨Z3177,(R Z6686 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4232 u84 84),(R Z7297 u85 85),(R u79 Z658 79)⟩,⟨Z1659,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6079 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),(R Z6777 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4542,(R Z7592 u108 108),(R Z886 u22 22)⟩,⟨(R Z1868 u108 108),Z5546,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2849 127),(R Z6222 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3517,(R (R Z6904 u70 70) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3741,(R (R Z7102 u74 74) u108 108),(R Z162 u12 12)⟩,⟨Z1282,Z4857,(R Z7796 u118 118),Z1282⟩,⟨(R Z2236 u108 108),Z5763,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6564 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7221 u82 82),(R u65 Z447 65)⟩,⟨Z1433,Z5155,Z1433,Z1433⟩,⟨(R Z2478 u40 40),Z5902,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3224 u118 118),(R Z6712 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4384,(R Z7338 u108 108),(R u15 Z728 15)⟩,⟨(R u106 Z1753 106),(R Z5291 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,(R (R Z6111 u74 74) u85 85),Z2664,Z2664⟩,⟨Z3347,Z6815,Z3347,Z3347⟩⟩,⟨⟨Z960,(R (R Z4606 u38 38) u102 102),Z7627,Z960⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6256,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3566,(R (R Z6934 u70 70) u85 85),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37920 ok37920)
