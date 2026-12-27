import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s20364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 882810539720867852) (lf 56628540137479) (lf 56628540137479)) (lf 9076798001593970114710) (lf 141304224653501)) (node (node (lf 9731907717) (lf 981902379597906006) (lf 9731907717) (lf 9731907717)) (node (lf 11437512784544503578646) (lf 7305541231908302716936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 106994141370981130044981282) (lf 3391773)) (node (node (lf 114908697043081) (lf 1008900885000749084) (lf 114908697043081) (lf 114908697043081)) (node (lf 118211393151111) (lf 9002947938064399990804) (lf 118211393151111) (lf 118211393151111)) (lf 16040960235) (lf 3244369)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (node (lf 132505178595473) (lf 118760544075846) (lf 132505178595473) (lf 132505178595473)) (lf 7986896947) (lf 119857706909763))) (node (node (node (lf 1204363) (lf 138551552344118) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 129749620613156) (lf 129204361732267) (lf 129204361732267)) (lf 15034163412) (lf 2056439)) (node (node (lf 13624369291) (lf 702640708586242064) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150619963546) (lf 118756383326216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315726437) (lf 3326247)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (node (lf 14027415693) (lf 15838576676) (lf 14027415693) (lf 14027415693)) (lf 16980517101) (lf 3375457)) (node (node (lf 6936696433977169445004) (lf 123153356161088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 133605092909203) (lf 127557442535506) (lf 133605092909203) (lf 133605092909203)) (lf 66528306045013) (lf 1080953530431176720))) (node (node (node (lf 4630814725) (lf 117658683621440) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961356) (lf 14497079384) (lf 129754989961356) (lf 129754989961356)) (lf 2072801) (lf 8657969249)) (node (node (lf 10537279629) (lf 117657408552976) (lf 10537279629) (lf 10537279629)) (node (lf 516151) (lf 103363488743436) (lf 516151) (lf 516151)) (lf 1099008067021611204) (lf 3506491)) (node (node (lf 10537312403) (lf 138550008840256) (lf 10537312403) (lf 10537312403)) (node (lf 1941645) (lf 127554489745446) (lf 1941645) (lf 1941645)) (lf 16175194287) (lf 3285391)) (node (node (lf 1564823) (lf 138552693194836) (lf 1564823) (lf 1564823)) (node (lf 119311307530437) (lf 7969930296323065118788) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975) (lf 94568940011548))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357025861650) (lf 1098987168514752575) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 12987084341976450662480) (lf 3326217)) (node (node (lf 13892722831) (lf 138550008840216) (lf 13892722831) (lf 13892722831)) (node (lf 1663171) (lf 114359142055956) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3342661)) (node (node (lf 10330573015638421454868) (lf 123156980039726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8781650092566125297806) (lf 115461338054716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074449) (lf 3187075)) (node (node (lf 123156108116112) (lf 8265123247394833252438) (lf 123156108116112) (lf 123156108116112)) (node (lf 9002984002601856041108) (lf 9002956978249003581520) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315707) (lf 107212853674012)))) (node (node (node (node (lf 90119) (lf 1335350) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 936853735249412108) (lf 15503581351) (lf 15503581351)) (lf 66526963769431) (lf 9445872513900345131196)) (node (node (lf 2885787659) (lf 1135024764781297750) (lf 2885787659) (lf 2885787659)) (node (lf 32439015923739) (lf 9127100424) (lf 32439015923739) (lf 32439015923739)) (lf 1876163) (lf 3408159)) (node (node (lf 7674566190327676371080) (lf 102265050841116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1035945575395639430) (lf 801731996492808228) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846250155) (lf 3227987)) (node (node (lf 85835946946058649289785356) (lf 8265105217603160948794) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 132506252353681) (lf 114362765934666) (lf 132506252353681) (lf 132506252353681)) (lf 16443662547) (lf 89619861782544))) (node (node (node (lf 1597587) (lf 927843788759089210) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 12819333180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12765696389844702937114) (lf 2023615)) (node (node (lf 15944059559947) (lf 774704907478597648) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311931) (lf 7969840191345168711688) (lf 68723839311931) (lf 68723839311931)) (lf 7852630117) (lf 3326251)) (node (node (lf 12013756563) (lf 11543248950) (lf 12013756563) (lf 12013756563)) (node (lf 1941707) (lf 1044942872669356068) (lf 1941707) (lf 1941707)) (lf 16980484269) (lf 3490145)) (node (node (lf 221207) (lf 116562057658446) (lf 221207) (lf 221207)) (node (lf 1744981) (lf 129756868477016) (lf 1744981) (lf 1744981)) (lf 13724936103172250566740) (lf 107212852920344))) (node (node (node (lf 10000375941) (lf 138549404860480) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 15838576735) (lf 61026049777679) (lf 61026049777679)) (lf 2072733) (lf 17249050849)) (node (node (lf 6346382602072256233604) (lf 9664659472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1441187619047702560) (lf 114358605185036) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7047274535) (lf 3375425)) (node (node (lf 14295408773) (lf 14631141466) (lf 14295408773) (lf 14295408773)) (node (lf 61028331806795) (lf 107763548586026) (lf 61028331806795) (lf 61028331806795)) (lf 16040911023) (lf 3506545)) (node (node (lf 2214830097) (lf 14362280022) (lf 2214830097) (lf 2214830097)) (node (lf 16443416787) (lf 9002983993249698086980) (lf 16443416787) (lf 16443416787)) (lf 66528306077785) (lf 878304192388087836))) (node (node (node (lf 11208417415) (lf 963883580894396494) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 1044946171204460618) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15101272273) (lf 3293453)) (node (node (lf 13892706439) (lf 123151745286168) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259480481796) (lf 129752305074196) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1621357445551800420) (lf 3260743)) (node (node (lf 1269787) (lf 524342) (lf 1269787) (lf 1269787)) (node (lf 62128917192783) (lf 134153036005436) (lf 62128917192783) (lf 62128917192783)) (lf 9445818464107210014928) (lf 3416479)) (node (node (lf 352291) (lf 1008926171352268890) (lf 352291) (lf 352291)) (node (lf 103367511432038939215151126) (lf 9003074085033454960744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084845) (lf 11544059968)))) (node (node (node (node (lf 1106053) (lf 116559171977270) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 1062930883168428052) (lf 1908873) (lf 1908873)) (lf 53332287332377) (lf 1007711)) (node (node (lf 5033517067) (lf 1080983770423492698) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648939) (lf 972852292208590856) (lf 103916399648939) (lf 103916399648939)) (lf 1892547) (lf 3178789)) (node (node (lf 936836693155217544) (lf 954848888547180572) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12175328519691862294538) (lf 12616957988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727060930661) (lf 3408215)) (node (node (lf 10478020865789331144716) (lf 14227767360) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 102158438002440724053245970) (lf 129755928952906) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315731) (lf 927831143100301328))) (node (node (node (lf 1409359877) (lf 1008908582051905594) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 13289119814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15101288661) (lf 2105473)) (node (node (lf 1206973497100812292) (lf 11543904272) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12685107373) (lf 8707836055084459556872) (lf 12685107373) (lf 12685107373)) (lf 7852564517) (lf 3227955)) (node (node (lf 1220629) (lf 12483657786) (lf 1220629) (lf 1220629)) (node (lf 15906513093) (lf 1062968266563715108) (lf 15906513093) (lf 15906513093)) (lf 7584210991) (lf 3342691)) (node (node (lf 1319067) (lf 131955220676686) (lf 1319067) (lf 1319067)) (node (lf 64327135158341) (lf 134156257230956) (lf 64327135158341) (lf 64327135158341)) (lf 16980549845) (lf 1335320))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 891820491177246788) (lf 131403384971407) (lf 131403384971407)) (lf 778331) (lf 3187075)) (node (node (lf 5301739535) (lf 10469212184) (lf 5301739535) (lf 5301739535)) (node (lf 1441222253865320480) (lf 129751768203276) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16040927463) (lf 3506497)) (node (node (lf 3691175943) (lf 16912842876) (lf 3691175943) (lf 3691175943)) (node (lf 100949364644900102929432590) (lf 103366038880306) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946281) (lf 3342709)) (node (node (lf 4362346521) (lf 138553095848026) (lf 4362346521) (lf 4362346521)) (node (lf 16443449557) (lf 9002947965552190685254) (lf 16443449557) (lf 16443449557)) (lf 13872528070710259417176) (lf 927831143905607708))) (node (node (node (lf 1122313) (lf 1008919579315667022) (lf 1122313) (lf 1122313)) (node (lf 12685041813) (lf 1098993765584617535) (lf 12685041813) (lf 12685041813)) (lf 15101206689) (lf 3522833)) (node (node (lf 44531361898505) (lf 14362001432) (lf 44531361898505) (lf 44531361898505)) (node (lf 14295801989) (lf 7674728321559367811092) (lf 14295801989) (lf 14295801989)) (lf 131957033582820) (lf 3195211)) (node (node (lf 6107127819) (lf 16107044918) (lf 6107127819) (lf 6107127819)) (node (lf 1513271053890756686) (lf 115461874925636) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1153054011731804368) (lf 3359103)) (node (node (lf 1466531) (lf 12818907144) (lf 1466531) (lf 1466531)) (lf 119311441748119) (lf 14020102025499227619388) (lf 116559776604244)))) (node (node (node (node (lf 1597573) (lf 123156241842230) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 107758515421220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 123159866687700) (lf 2105595)) (node (node (lf 11476770955) (lf 1135030262339436640) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109995) (lf 108860778528776) (lf 138001260109995) (lf 138001260109995)) (lf 1925283) (lf 3309861)) (node (node (lf 5570207763) (lf 119857237147676) (lf 5570207763) (lf 5570207763)) (node (lf 8634058124478159274122) (lf 13959299108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177963) (lf 3391835)) (node (node (lf 103914386137229) (lf 983104) (lf 103914386137229) (lf 103914386137229)) (node (lf 133605092925651) (lf 127557308317776) (lf 133605092925651) (lf 133605092925651)) (lf 2007157) (lf 963877532305375248))) (node (node (node (lf 2483134469) (lf 1135009371618508858) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 13960208464) (lf 130304812884109) (lf 130304812884109)) (lf 14698586269) (lf 8658067521)) (node (node (lf 11610988683) (lf 9664200720) (lf 11610988683) (lf 11610988683)) (node (lf 16980091053) (lf 9395535884) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3424567)) (node (node (lf 10182981046451145187346) (lf 116559775957056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906513037) (lf 107763280150566) (lf 15906513037) (lf 15906513037)) (lf 110620845065368920025317422) (lf 3178861)) (node (node (lf 1269911) (lf 119860995244116) (lf 1269911) (lf 1269911)) (node (lf 48933972254741) (lf 7969885260326791331908) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479) (lf 119859854393368))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 936856481008582724) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827035) (lf 3326211)) (node (node (lf 5301985295) (lf 1409048) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 882786895388770324) (lf 614467) (lf 614467)) (lf 16040911047) (lf 3195205)) (node (node (lf 117657878806662) (lf 1135030262943416416) (lf 117657878806662) (lf 117657878806662)) (node (lf 131405532717199) (lf 129754318340146) (lf 131405532717199) (lf 131405532717199)) (lf 13577380161132323242088) (lf 3424633)) (node (node (lf 6510092321) (lf 16107110512) (lf 6510092321) (lf 6510092321)) (node (lf 134704738771093) (lf 9002983994349209714758) (lf 134704738771093) (lf 134704738771093)) (lf 8255135803) (lf 981874339434151964))) (node (node (node (lf 1188963496369373188) (lf 981901277938794580) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134153036513428) (lf 5460866824533992112136) (lf 134153036513428) (lf 134153036513428)) (lf 942181) (lf 3326229)) (node (node (lf 79724190736521) (lf 983064) (lf 79724190736521) (lf 79724190736521)) (node (lf 12027664488512300269574) (lf 9002893894868871446548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7315742763) (lf 3359055)) (node (node (lf 12550643867) (lf 954865381221597242) (lf 12550643867) (lf 12550643867)) (node (lf 16174948559) (lf 134153572876356) (lf 16174948559) (lf 16174948559)) (lf 8255348851) (lf 3539327)) (node (node (lf 1315106069256880132) (lf 936853734980976648) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 9076798002144061571270) (lf 16980599029) (lf 119859855065178))))) (node (node (node (node (node (lf 90117) (lf 954870335063883822) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 882782499154460684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1777753) (lf 17249050813)) (node (node (lf 79174032212100) (lf 1008923977362178134) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503480342) (lf 666607514057605128) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1892581) (lf 3490077)) (node (node (lf 114909770817677) (lf 94568469954588) (lf 114909770817677) (lf 114909770817677)) (node (lf 1035945575865442498) (lf 7969939277134040809492) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15906726059) (lf 3293521)) (node (node (lf 15944730714125) (lf 12483231802) (lf 15944730714125) (lf 15944730714125)) (node (lf 16175079633) (lf 127556637229126) (lf 16175079633) (lf 16175079633)) (lf 7718199347) (lf 89619861536784))) (node (node (node (lf 1335435) (lf 102265520652346) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 12819152934) (lf 102815948431499) (lf 102815948431499)) (lf 1794139) (lf 2056431)) (node (node (lf 13624500363) (lf 94567663861776) (lf 13624500363) (lf 13624500363)) (node (lf 9224227823600260169882) (lf 127552476479496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852597349) (lf 3162411)) (node (node (lf 14161191059) (lf 9298113862040845713436) (lf 14161191059) (lf 14161191059)) (node (lf 1663173) (lf 16375513124) (lf 1663173) (lf 1663173)) (lf 16175177901) (lf 3408225)) (node (node (lf 270363) (lf 1135030259721961536) (lf 270363) (lf 270363)) (node (lf 8043744303020015894674) (lf 129756465823826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13724936103172250681428) (lf 1134996725959720976))) (node (node (node (lf 9463472261) (lf 119857706909760) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 14967046232) (lf 1433647) (lf 1433647)) (lf 1843357) (lf 8657969217)) (node (node (lf 11611021453) (lf 119856431841296) (lf 11611021453) (lf 11611021453)) (node (lf 516143) (lf 107761535320076) (lf 516143) (lf 516143)) (lf 1892455) (lf 3522875)) (node (node (lf 14295408787) (lf 13825835086) (lf 14295408787) (lf 14295408787)) (node (lf 1062963874826322060) (lf 129753513033766) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16040943823) (lf 3375473)) (node (node (lf 1564815) (lf 119861129461846) (lf 1564815) (lf 1564815)) (node (lf 134704738771155) (lf 9002947964452679057476) (lf 134704738771155) (lf 134704738771155)) (lf 135805928259798) (lf 89620667088924))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (node (lf 12550824083) (lf 936859779543466058) (lf 12550824083) (lf 12550824083)) (lf 12987084341976450662432) (lf 3391755)) (node (node (lf 11745222795) (lf 442392) (lf 11745222795) (lf 11745222795)) (node (lf 1728707) (lf 115458653700116) (lf 1728707) (lf 1728707)) (lf 9076870068535266164902) (lf 3162439)) (node (node (lf 10330573011789929414664) (lf 11677925422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8781650092566125265038) (lf 118759872987196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419347177) (lf 3219847)) (node (node (lf 1335331) (lf 8855446079352376918102) (lf 1335331) (lf 1335331)) (node (lf 1761367) (lf 9002983999846767853648) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 1134996726765027356)))) (node (node (node (node (lf 155655) (lf 1597494) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 12819005460) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287348761) (lf 1056891)) (node (node (lf 5033271307) (lf 1135024766928781398) (lf 5033271307) (lf 5033271307)) (node (lf 67623924949035) (lf 882780298319003656) (lf 67623924949035) (lf 67623924949035)) (lf 1876131) (lf 3473695)) (node (node (lf 936828446616682632) (lf 7822257242551085383708) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12175328519692063694914) (lf 972868784883023908) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 15772246187) (lf 3277139)) (node (node (lf 10477894764999764770828) (lf 1008908579166224442) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1080987069898670224) (lf 115462277578826) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16443662515) (lf 837759150552727568))) (node (node (node (lf 7158066364012550996100) (lf 954865386523361338) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 13153894463) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 14698569931) (lf 1958111)) (node (node (lf 15944059559941) (lf 702640711002193936) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570860061) (lf 7453367386077380771848) (lf 68723570860061) (lf 68723570860061)) (lf 7315693637) (lf 3359023)) (node (node (lf 14161240211) (lf 1409078) (lf 14161240211) (lf 14161240211)) (node (lf 1663117) (lf 1062957271447273508) (lf 1663117) (lf 1663117)) (lf 9298240007368016167084) (lf 3514795)) (node (node (lf 778267) (lf 117661569302606) (lf 778267) (lf 778267)) (node (lf 48933972369477) (lf 134154915053656) (lf 48933972369477) (lf 48933972369477)) (lf 16980549875) (lf 13086670872))) (node (node (node (lf 13221601413) (lf 13825761358) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 16376127604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1135030266031145116) (lf 17248952545)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 1441222253865320508) (lf 115458116829196) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7986798663) (lf 3408193)) (node (node (lf 954848892909928580) (lf 15033794656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 61028331806791) (lf 114360618450986) (lf 61028331806791) (lf 61028331806791)) (lf 16040714415) (lf 3539313)) (node (node (lf 4362346525) (lf 123159932829786) (lf 4362346525) (lf 4362346525)) (node (lf 14295916693) (lf 8707908145663846449220) (lf 14295916693) (lf 14295916693)) (lf 113643749955258445950943320) (lf 89620667170844))) (node (node (node (lf 13355901063) (lf 981897979403911246) (lf 13355901063) (lf 13355901063)) (node (lf 1548467) (lf 1062963868517261392) (lf 1548467) (lf 1548467)) (lf 17248821465) (lf 3326221)) (node (node (lf 13892968591) (lf 8053587992) (lf 13892968591) (lf 13892968591)) (node (lf 11953940565910645915652) (lf 134150351650836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1621361843598311524) (lf 3293511)) (node (node (lf 3959660571) (lf 14227767350) (lf 3959660571) (lf 3959660571)) (node (lf 53331750412305) (lf 108864805060676) (lf 53331750412305) (lf 53331750412305)) (lf 1153054011731837160) (lf 3441021)) (node (node (lf 417827) (lf 1080987063925211232) (lf 417827) (lf 417827)) (lf 103367511432038939215052822) (lf 70926889558125) (lf 1409187)))) (node (node (node (node (lf 1138821) (lf 116561319460918) (lf 1138821) (lf 1138821)) (node (lf 15570616456) (lf 516132) (lf 15570616456) (lf 15570616456)) (lf 66526426865689) (lf 974959)) (node (node (lf 80396297311661228071944203) (lf 1135026963804553306) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103916399648923) (lf 91268592222216) (lf 103916399648923) (lf 103916399648923)) (lf 1892515) (lf 3195173)) (node (node (lf 1543675923) (lf 1008892084880932892) (lf 1543675923) (lf 1543675923)) (node (lf 14698537163) (lf 13153894436) (lf 14698537163) (lf 14698537163)) (lf 1639371844329750628) (lf 3473751)) (node (node (lf 10478020867438799912972) (lf 14630469696) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102158438020455122562727954) (lf 134153975529546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315699) (lf 954852740864573456))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 13557555274) (lf 103915460059277) (lf 103915460059277)) (lf 1843419) (lf 8658067577)) (node (node (lf 1206980094170578948) (lf 954857688666898448) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16980091067) (lf 666609713080860684) (lf 16980091067) (lf 16980091067)) (lf 6778560549) (lf 3309875)) (node (node (lf 46730922074131) (lf 102266125090874) (lf 46730922074131) (lf 46730922074131)) (node (lf 14027366541) (lf 1099005860212703268) (lf 14027366541) (lf 14027366541)) (lf 7449960527) (lf 3178857)) (node (node (lf 1319063) (lf 13825409102) (lf 1319063) (lf 1319063)) (node (lf 46734814781461) (lf 7969876248729490063420) (lf 46734814781461) (lf 46734814781461)) (lf 16443547861) (lf 1597464))) (node (node (node (lf 2617319431) (lf 14631329882) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 909834889686761540) (lf 855780147877691534) (lf 855780147877691534)) (lf 778327) (lf 3219847)) (node (node (lf 3154239499) (lf 1008892084880637976) (lf 3154239499) (lf 3154239499)) (node (lf 1597507) (lf 134149814779916) (lf 1597507) (lf 1597507)) (lf 16577798375) (lf 3522881)) (node (node (lf 5838921751) (lf 1008922876307046484) (lf 5838921751) (lf 5838921751)) (node (lf 131405666967751) (lf 107764085456946) (lf 131405666967751) (lf 131405666967751)) (lf 62129856946257) (lf 3252619)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (node (lf 14564368533) (lf 7969939304621831503942) (lf 14564368533) (lf 14564368533)) (lf 2056315) (lf 927848736091652124))) (node (node (node (lf 13745036271623) (lf 1080977171206242382) (lf 13745036271623) (lf 13745036271623)) (node (lf 1548437) (lf 1044953867785855064) (lf 1548437) (lf 1548437)) (lf 141302345441489) (lf 3178773)) (node (node (lf 44531361882121) (lf 14630469656) (lf 44531361882121) (lf 44531361882121)) (node (lf 125908377182341) (lf 7748515297854340235284) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 3244363)) (node (node (lf 6107389979) (lf 983094) (lf 6107389979) (lf 6107389979)) (node (lf 1513262256791076880) (lf 118760409858116) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1153054011597586640) (lf 3383707)) (node (node (lf 160531180961796) (lf 882810539452432392) (lf 160531180961796) (lf 160531180961796)) (lf 135804250415303) (lf 14020102025499227553852) (lf 116561320181844)))) (node (node (node (node (lf 1138823) (lf 123158389325878) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 111057050353700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 123159866687700) (lf 2105591)) (node (node (lf 11476787339) (lf 1135030264486920288) (lf 11476787339) (lf 11476787339)) (node (lf 7010609527555859234970) (lf 111059801817096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990851) (lf 3326245)) (node (node (lf 5570453523) (lf 123155772080156) (lf 5570453523) (lf 5570453523)) (node (lf 14027415749) (lf 14093533220) (lf 14027415749) (lf 14027415749)) (lf 15906726061) (lf 3490139)) (node (node (lf 10537312397) (lf 16912449600) (lf 10537312397) (lf 10537312397)) (node (lf 118211795902611) (lf 129756331606096) (lf 118211795902611) (lf 118211795902611)) (lf 68727597867123) (lf 981874338628845584))) (node (node (node (lf 4630618117) (lf 1135014320964337722) (lf 4630618117) (lf 4630618117)) (node (lf 103365704237196) (lf 13959422032) (lf 103365704237196) (lf 103365704237196)) (lf 2072795) (lf 8658034801)) (node (node (lf 95117487743109) (lf 1134986279256588304) (lf 95117487743109) (lf 95117487743109)) (node (lf 1135011022429847708) (lf 882782497342259212) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16443613413) (lf 3359035)) (node (node (lf 10182981044251920580612) (lf 123156845822016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1941701) (lf 108862791794726) (lf 1941701) (lf 1941701)) (lf 16175194347) (lf 3244397)) (node (node (lf 1269903) (lf 123159530176596) (lf 1269903) (lf 1269903)) (node (lf 64327403610133) (lf 9002902928456405270596) (lf 64327403610133) (lf 64327403610133)) (lf 8121147447) (lf 123156241842200))) (node (node (node (lf 4765048839) (lf 1335416) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 945863680263340100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827031) (lf 3350935)) (node (node (lf 9731956875) (lf 116559775957016) (lf 9731956875) (lf 9731956875)) (node (lf 680003) (lf 97866467393556) (lf 680003) (lf 680003)) (lf 16040911015) (lf 3227973)) (node (node (lf 13745439023113) (lf 138550008840312) (lf 13745439023113) (lf 13745439023113)) (node (lf 131405532684431) (lf 107764756545596) (lf 131405532684431) (lf 131405532684431)) (lf 13577380161132323242064) (lf 3449251)) (node (node (lf 10805813393) (lf 138554572243056) (lf 10805813393) (lf 10805813393)) (node (lf 16443416773) (lf 7969930299621600002122) (lf 16443416773) (lf 16443416773)) (lf 16980599027) (lf 1008895937198424092))) (node (node (node (lf 1188963496839159814) (lf 1008922877850550356) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 30239992635415) (lf 630578717038575624) (lf 30239992635415) (lf 30239992635415)) (lf 876647) (lf 3424537)) (node (node (lf 114908697059469) (lf 16912449560) (lf 114908697059469) (lf 114908697059469)) (node (lf 12027736546106338197510) (lf 9002902902068126203924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8255266891) (lf 3457359)) (node (node (lf 12550627467) (lf 1008908577555349562) (lf 12550627467) (lf 12550627467)) (node (lf 14027448465) (lf 111063962566726) (lf 14027448465) (lf 14027448465)) (lf 7852679251) (lf 107212852977692)) (node (node (lf 1315106069256880132) (lf 1062954524547579912) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8191327264458147414166) (lf 139105067180221) (lf 123156846370912))))) (node (node (node (node (node (lf 155653) (lf 102265520603190) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 891817738975625228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 66526426882133) (lf 16980549869)) (node (node (lf 1138699) (lf 1080981569252753494) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 81372987424776) (lf 1531963) (lf 1531963)) (lf 1925349) (lf 3522845)) (node (node (lf 114909770817673) (lf 95667980976156) (lf 114909770817673) (lf 114909770817673)) (node (lf 963883583311200390) (lf 9002956945263654748180) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943787) (lf 3342673)) (node (node (lf 33537051025429) (lf 138550948364346) (lf 33537051025429) (lf 33537051025429)) (node (lf 15101206673) (lf 129755660517446) (lf 15101206673) (lf 15101206673)) (lf 16577896691) (lf 734172510832263184))) (node (node (node (lf 1597579) (lf 12483584058) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 12819185706) (lf 129205167038635) (lf 129205167038635)) (lf 67626072694859) (lf 2056383)) (node (node (lf 7453250302387237781643) (lf 79169132363792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (lf 7047258181) (lf 3244331)) (node (node (lf 12013723795) (lf 8265105201110486532124) (lf 12013723795) (lf 12013723795)) (node (lf 15906463941) (lf 972880879511109668) (lf 15906463941) (lf 15906463941)) (lf 16980484325) (lf 3440993)) (node (node (lf 270359) (lf 1135039055815114816) (lf 270359) (lf 270359)) (node (lf 8929188018558074372242) (lf 134154512400466) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13724918087124272316500) (lf 89620666875928))) (node (node (node (lf 10000343173) (lf 123156241842240) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 15570821224) (lf 25841409253391) (lf 25841409253391)) (lf 2072789) (lf 8657838145)) (node (node (lf 11610988677) (lf 123154966773776) (lf 11610988677) (lf 11610988677)) (node (lf 1564859) (lf 108861046964236) (lf 1564859) (lf 1564859)) (lf 7449944167) (lf 3309885)) (node (node (lf 10537312389) (lf 14228488276) (lf 10537312389) (lf 10537312389)) (node (lf 1695823) (lf 7969876236634862157862) (lf 1695823) (lf 1695823)) (lf 16040943791) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 123159664394326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119311307530389) (lf 7969939303522319876164) (lf 119311307530389) (lf 119311307530389)) (lf 66528440393833) (lf 107212853133340))) (node (node (node (lf 11208351879) (lf 954876381639639118) (lf 11208351879) (lf 11208351879)) (node (lf 16308986035) (lf 945866978798223434) (lf 16308986035) (lf 16308986035)) (lf 12987084341976450596896) (lf 3178765)) (node (node (lf 13892706443) (lf 102262634922008) (lf 13892706443) (lf 13892706443)) (node (lf 1459221260487139394) (lf 118757188632596) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1908841) (lf 3211591)) (node (node (lf 10330573015638421454856) (lf 138550143057966) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8781650092016033906830) (lf 127555966140476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721) (lf 3375485)) (node (node (lf 303139) (lf 1008923972329013334) (lf 303139) (lf 303139)) (node (lf 48934106587207) (lf 9002984000946279481426) (lf 48934106587207) (lf 48934106587207)) (lf 9298289549712696230074) (lf 11544059958)))) (node (node (node (node (lf 155659) (lf 113260637044790) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 882786897200971796) (lf 1368201) (lf 1368201)) (lf 66526426882073) (lf 1056863)) (node (node (lf 2885804043) (lf 1008926176385433690) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550665754) (lf 891787497707962376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925351) (lf 3490079)) (node (node (lf 936836693155233932) (lf 837755300651417628) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12175256455500754599946) (lf 11408850980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9224444023324234301610) (lf 3293523)) (node (node (lf 10478020867438799962132) (lf 1135009369001230394) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1728595) (lf 118760812511306) (lf 1728595) (lf 1728595)) (lf 16577880275) (lf 89619861864464))) (node (node (node (lf 1089541) (lf 963872585778118714) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 13154902084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16846119115) (lf 1958079)) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723839311901) (lf 7969876220142187741192) (lf 68723839311901) (lf 68723839311901)) (lf 7315693605) (lf 3506479)) (node (node (lf 14161436819) (lf 123156845822006) (lf 14161436819) (lf 14161436819)) (node (lf 15906463885) (lf 1098986069003108388) (lf 15906463885) (lf 15906463885)) (lf 1957999) (lf 3539297)) (node (node (lf 778263) (lf 119860592590926) (lf 778263) (lf 778263)) (node (lf 64327403610195) (lf 129757942218856) (lf 64327403610195) (lf 64327403610195)) (lf 16443662549) (lf 102265520603160))) (node (node (node (lf 13221666949) (lf 13826023502) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 16375513183) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1826911) (lf 141304157569248)) (node (node (lf 1140973579) (lf 94568469200920) (lf 1140973579) (lf 1140973579)) (node (lf 11806492703664705601568) (lf 118756651761676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986798631) (lf 3440961)) (node (node (lf 3691192343) (lf 16107536496) (lf 3691192343) (lf 3691192343)) (node (lf 61028197556295) (lf 118758665027626) (lf 61028197556295) (lf 61028197556295)) (lf 8855513644349823500462) (lf 3277173)) (node (node (lf 6509830173) (lf 131956025983066) (lf 6509830173) (lf 6509830173)) (node (lf 117112149942421) (lf 9003056050843736145988) (lf 117112149942421) (lf 117112149942421)) (lf 13872528070710259515496) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 981897981551394894) (lf 13356032135) (lf 13356032135)) (node (lf 1466517) (lf 1098992666072973375) (lf 1466517) (lf 1466517)) (lf 15101272225) (lf 3457297)) (node (node (lf 7600842263877932630150) (lf 13825064984) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953940565910645915652) (lf 7231925398996240449556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175145191) (lf 3342663)) (node (node (lf 6107144219) (lf 14362001462) (lf 6107144219) (lf 6107144219)) (node (lf 62127843434513) (lf 111063828348996) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587536) (lf 3506557)) (node (node (lf 1368227) (lf 1564767) (lf 1368227) (lf 1368227)) (lf 119311441748167) (lf 68727329366077) (lf 1597612)))) (node (node (node (node (lf 1204357) (lf 119857706909750) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1564708) (lf 1400875) (lf 1400875)) (lf 66526963769369) (lf 974943)) (node (node (lf 9597722763) (lf 1135026965952036954) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393259) (lf 103363220307976) (lf 138001394393259) (lf 138001394393259)) (lf 1990891) (lf 3227941)) (node (node (lf 1812111379) (lf 85769960554524) (lf 1812111379) (lf 1812111379)) (node (lf 15772278987) (lf 13288128548) (lf 15772278987) (lf 15772278987)) (lf 1639378441399517284) (lf 3490135)) (node (node (lf 10537361557) (lf 15033172032) (lf 10537361557) (lf 10537361557)) (node (lf 102158438020456222074355730) (lf 115462680232016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16309182643) (lf 954870333050617872))) (node (node (node (lf 4630585349) (lf 1080966176089964602) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 13556768842) (lf 130304812884139) (lf 130304812884139)) (lf 15101288605) (lf 8658067569)) (node (node (lf 95117487743115) (lf 94567664648208) (lf 95117487743115) (lf 95117487743115)) (node (lf 139100906021037) (lf 81373255860236) (lf 139100906021037) (lf 139100906021037)) (lf 15906709733) (lf 3326259)) (node (node (lf 46731190542357) (lf 1135009372222488634) (lf 46731190542357) (lf 46731190542357)) (node (lf 1941713) (lf 1099008059235991588) (lf 1941713) (lf 1941713)) (lf 7449960495) (lf 3211625)) (node (node (lf 1319055) (lf 138552290541646) (lf 1319055) (lf 1319055)) (node (lf 64327135158293) (lf 7969930291925018607676) (lf 64327135158293) (lf 64327135158293)) (lf 1135041812513980628) (lf 113262784528408))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 909834883244310596) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778319) (lf 3285391)) (node (node (lf 5301723147) (lf 85769960259608) (lf 5301723147) (lf 5301723147)) (node (lf 565315) (lf 8707908114877520871436) (lf 565315) (lf 565315)) (lf 15638257863) (lf 3547567)) (node (node (lf 14429642899) (lf 116559776251988) (lf 14429642899) (lf 14429642899)) (node (lf 131405532717255) (lf 114361155321906) (lf 131405532717255) (lf 131405532717255)) (lf 62129722695761) (lf 3375481)) (node (node (lf 4362346513) (lf 15033368672) (lf 4362346513) (lf 4362346513)) (node (lf 134704738771141) (lf 9002956972751445442630) (lf 134704738771141) (lf 134704738771141)) (lf 8389615707) (lf 954852741669879836))) (node (node (node (lf 13745036271621) (lf 1135020368882270286) (lf 13745036271621) (lf 13745036271621)) (node (lf 2007229) (lf 1062968266563772504) (lf 2007229) (lf 2007229)) (lf 9445746397715736690848) (lf 3277077)) (node (node (lf 10035172900632860393480) (lf 15033171992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1026937276495052932) (lf 7969876226739257507860) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449976939) (lf 3293515)) (node (node (lf 10537361555) (lf 16912449590) (lf 10537361555) (lf 10537361555)) (node (lf 1513271052884099088) (lf 127556503011396) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1990771) (lf 3408255)) (node (node (lf 160535408844834) (lf 891817738707189768) (lf 160535408844834) (lf 160535408844834)) (lf 119311441649815) (lf 14020088513050675347516) (lf 117659288232022)))) (node (node (node (node (lf 1204359) (lf 131952334995510) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 114355585286180) (lf 102816082665643) (lf 102816082665643)) (lf 14564376788) (lf 2105583)) (node (node (lf 13624270987) (lf 1135039058432458864) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150620029098) (lf 114358336749576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990819) (lf 3162407)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 1712331) (lf 14496235556) (lf 1712331) (lf 1712331)) (lf 139104396091621) (lf 3539291)) (node (node (lf 12684861589) (lf 1135023662652096576) (lf 12684861589) (lf 12684861589)) (node (lf 133605361377491) (lf 134154378182736) (lf 133605361377491) (lf 133605361377491)) (lf 68727329415253) (lf 981891930814890000))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 129754989961386) (lf 14094426194) (lf 129754989961386) (lf 129754989961386)) (lf 1794205) (lf 8658034785)) (node (node (lf 9731940485) (lf 113259361976336) (lf 9731940485) (lf 9731940485)) (node (lf 532543) (lf 1044912086343516172) (lf 532543) (lf 532543)) (lf 15906676933) (lf 3391803)) (node (node (lf 10182981046450943836164) (lf 131952938975296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613965) (lf 114360350015526) (lf 1613965) (lf 1613965)) (lf 16175194343) (lf 3342701)) (node (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 64327135043605) (lf 9002920942854914785348) (lf 64327135043605) (lf 64327135043605)) (lf 7986667575) (lf 138549404860440))) (node (node (node (lf 9597689991) (lf 1597560) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 1044942872669577284) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3211529)) (node (node (lf 9731956871) (lf 123156845821976) (lf 9731956871) (lf 9731956871)) (node (lf 1614019) (lf 103364025614356) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 3260741)) (node (node (lf 48930482233365) (lf 11677466670) (lf 48930482233365) (lf 48930482233365)) (node (lf 8781650092566125297862) (lf 108864268189756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577380161132323209296) (lf 3506553)) (node (node (lf 15100813469) (lf 16912449656) (lf 15100813469) (lf 15100813469)) (node (lf 14295802005) (lf 9002947967751213940810) (lf 14295802005) (lf 14295802005)) (lf 16980599019) (lf 1080953531236483100))) (node (node (node (lf 1188963496839159812) (lf 1080980469741125716) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 65424633258023) (lf 76974940848136) (lf 65424633258023) (lf 65424633258023)) (lf 942183) (lf 3490073)) (node (node (lf 114908697059465) (lf 1008923970718318616) (lf 114908697059465) (lf 114908697059465)) (node (lf 12027736550504384708614) (lf 7748569341049868779540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8255266859) (lf 3490127)) (node (node (lf 14698373275) (lf 102262634971194) (lf 14698373275) (lf 14698373275)) (node (lf 132506252353743) (lf 114362497499206) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219) (lf 10939293760)) (node (node (lf 1368103) (lf 12818939916) (lf 1368103) (lf 1368103)) (lf 9076798002144061571222) (lf 16980598973) (lf 131952939393136))))) (node (node (node (node (node (lf 548869) (lf 10939269174) (lf 548869) (lf 548869)) (node (lf 11745419399) (lf 909832137485139980) (lf 11745419399) (lf 11745419399)) (lf 48934106603545) (lf 16980549821)) (node (node (lf 1006739467) (lf 1080981571400237142) (lf 1006739467) (lf 1006739467)) (node (lf 33539064487979) (lf 7231790284410349322248) (lf 33539064487979) (lf 33539064487979)) (lf 1990885) (lf 3359007)) (node (node (lf 720655664502898824) (lf 10469425180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1035941177349128326) (lf 11140382756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846250187) (lf 3162451)) (node (node (lf 33537050976269) (lf 9298113878533520130106) (lf 33537050976269) (lf 33537050976269)) (node (lf 16174948497) (lf 134153707094086) (lf 16174948497) (lf 16174948497)) (lf 16846332147) (lf 94568939913232))) (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (node (lf 129204227498123) (lf 12819251250) (lf 129204227498123) (lf 129204227498123)) (lf 12765696389844703002650) (lf 2023663)) (node (node (lf 1155085) (lf 9663873040) (lf 1155085) (lf 1155085)) (node (lf 35738222026781) (lf 134149546344456) (lf 35738222026781) (lf 35738222026781)) (lf 7047258149) (lf 3309867)) (node (node (lf 14161207443) (lf 1134992876326813724) (lf 14161207443) (lf 14161207443)) (node (lf 13624713357) (lf 972885277557686308) (lf 13624713357) (lf 13624713357)) (lf 15906676909) (lf 3473761)) (node (node (lf 778273) (lf 138546787582016) (lf 778273) (lf 778273)) (node (lf 8929206032956583854226) (lf 127557845188696) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13724936101522781798484) (lf 85766403489816))) (node (node (node (lf 13221568645) (lf 131952334995520) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 15839256684) (lf 61026049810471) (lf 61026049810471)) (lf 1745053) (lf 17249050865)) (node (node (lf 11611119757) (lf 131951059927056) (lf 11611119757) (lf 11611119757)) (node (lf 1564847) (lf 111060070252556) (lf 1564847) (lf 1564847)) (lf 7047274567) (lf 3350935)) (node (node (lf 14295474325) (lf 14362706006) (lf 14295474325) (lf 14295474325)) (node (lf 44535523139655) (lf 103365502009386) (lf 44535523139655) (lf 44535523139655)) (lf 16040911055) (lf 3482023)) (node (node (lf 2214830105) (lf 131955757547606) (lf 2214830105) (lf 2214830105)) (node (lf 14295916741) (lf 9002956971651933814852) (lf 14295916741) (lf 14295916741)) (lf 70926621122665) (lf 837759151358033948))) (node (node (node (lf 13355835527) (lf 954876383787122766) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 972888576562495562) (lf 16308920467) (lf 16308920467)) (lf 106390194929471083827036192) (lf 3244301)) (node (node (lf 11745222791) (lf 524312) (lf 11745222791) (lf 11745222791)) (node (lf 1459212463387459588) (lf 127553281785876) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 66528037642341) (lf 3227975)) (node (node (lf 10330573015638421438472) (lf 12482723894) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1712209) (lf 129754989428796) (lf 1712209) (lf 1712209)) (lf 141303419314385) (lf 3391869)) (node (node (lf 319523) (lf 9298167937122211463254) (lf 319523) (lf 319523)) (node (lf 65426780905495) (lf 8707908156658962727000) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 102266125443130)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 909808494965243924) (lf 1908903) (lf 1908903)) (lf 66526963769429) (lf 1007735)) (node (node (lf 5033385995) (lf 1080983768276009050) (lf 5033385995) (lf 5033385995)) (node (lf 94905178124558541550600218) (lf 936823494652755976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990887) (lf 3522847)) (node (node (lf 936836693155233928) (lf 10469507100) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12175328513094792527882) (lf 11945787428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941613) (lf 3359063)) (node (node (lf 10478020867438799962124) (lf 13825065024) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 50033618231379) (lf 127556905664586) (lf 50033618231379) (lf 50033618231379)) (lf 16577880243) (lf 10939924496))) (node (node (node (lf 872488965) (lf 981886984287633466) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 13154115652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9224371956382669815962) (lf 9445859000902036996286)) (node (node (lf 9887580933094851559428) (lf 94567664107536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1423172670715281436) (lf 8560172030501967134728) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 7852564549) (lf 3162419)) (node (node (lf 7748434236364146507923) (lf 102266124632122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1712325) (lf 972891874627551268) (lf 1712325) (lf 1712325)) (lf 7584211023) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 123159127523406) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933972369429) (lf 134155988795496) (lf 48933972369429) (lf 48933972369429)) (lf 16980549861) (lf 107214866432024))) (node (node (node (lf 882786900221427845) (lf 14228676692) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 131403384971431) (lf 882808887433527356) (lf 131403384971431) (lf 131403384971431)) (lf 794719) (lf 3162371)) (node (node (lf 3154255887) (lf 85766202163224) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705601568) (lf 127552744914956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 6912794663) (lf 3473729)) (node (node (lf 5838675991) (lf 1409144) (lf 5838675991) (lf 5838675991)) (node (lf 100949364644900102929465358) (lf 7969930282029413957674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385) (lf 3309941)) (node (node (lf 2214797329) (lf 14630715482) (lf 2214797329) (lf 2214797329)) (node (lf 14564368581) (lf 9003074065242245660740) (lf 14564368581) (lf 14564368581)) (lf 13872528070710259515480) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 1008919577168183374) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2007219) (lf 1062964968028889170) (lf 2007219) (lf 2007219)) (lf 17248821457) (lf 3490065)) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 15369674949) (lf 7305793440084505690132) (lf 15369674949) (lf 15369674949)) (lf 16175145189) (lf 3162443)) (node (node (lf 3959644171) (lf 15033172022) (lf 3959644171) (lf 3959644171)) (node (lf 62128917192721) (lf 114362363281476) (lf 62128917192721) (lf 62128917192721)) (lf 1153054011731837136) (lf 3539325)) (node (node (lf 1400995) (lf 860264503768612872) (lf 1400995) (lf 1400995)) (lf 135804250415315) (lf 14020102025499227619436) (lf 113261241720910)))) (node (node (node (node (lf 1335429) (lf 119859854393398) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 778276) (lf 58827831894059) (lf 58827831894059)) (lf 123709622509781) (lf 115457138689183988937637950)) (node (node (lf 10403029131) (lf 1080987066810892384) (lf 10403029131) (lf 10403029131)) (node (lf 102816351084699) (lf 107761266884616) (lf 102816351084699) (lf 102816351084699)) (lf 1925315) (lf 3260709)) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (node (lf 13893197963) (lf 13556596772) (lf 13893197963) (lf 13893197963)) (lf 139104396091627) (lf 3359067)) (node (node (lf 10805813397) (lf 16107044928) (lf 10805813397) (lf 10805813397)) (node (lf 120410953392339) (lf 118761215164496) (lf 120410953392339) (lf 120410953392339)) (lf 9224480056519836713138) (lf 963859940119330832))) (node (node (node (lf 1409392645) (lf 102265521111098) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 13959299135) (lf 130303739125901) (lf 130303739125901)) (lf 1794261) (lf 8658067553)) (node (node (lf 9731940491) (lf 1135001673762045968) (lf 9731940491) (lf 9731940491)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (lf 16443580645) (lf 3359031)) (node (node (lf 10182728842672787832836) (lf 1409088) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1712269) (lf 103365233573926) (lf 1712269) (lf 1712269)) (lf 7449731119) (lf 3309929)) (node (node (lf 1564833) (lf 117661971955796) (lf 1564833) (lf 1564833)) (node (lf 64327403610181) (lf 9002983988851651575868) (lf 64327403610181) (lf 64327403610181)) (lf 2023543) (lf 116561319460888))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 936856487451033668) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1843423) (lf 3318163)) (node (node (lf 5301723143) (lf 11543248920) (lf 5301723143) (lf 5301723143)) (node (lf 581699) (lf 9932406804) (lf 581699) (lf 581699)) (lf 15638257831) (lf 3178821)) (node (node (lf 14429642887) (lf 123156846018656) (lf 14429642887) (lf 14429642887)) (node (lf 113813078204559) (lf 118759201898546) (lf 113813078204559) (lf 113813078204559)) (lf 70926084186193) (lf 3408249)) (node (node (lf 6509830161) (lf 138553498501216) (lf 6509830161) (lf 6509830161)) (node (lf 119311307415701) (lf 8707836089169320017990) (lf 119311307415701) (lf 119311307415701)) (lf 8389615675) (lf 963859940924637212))) (node (node (node (lf 1188959098322862084) (lf 963886879429279828) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2007189) (lf 1098997064119550015) (lf 2007189) (lf 2007189)) (lf 876645) (lf 3293461)) (node (node (lf 10035389081661512728588) (lf 16107044888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1630279) (lf 8560172037099036901396) (lf 1630279) (lf 1630279)) (lf 7315742795) (lf 3342667)) (node (node (lf 10537361547) (lf 12482773050) (lf 10537361547) (lf 10537361547)) (node (lf 15101206735) (lf 129755526299716) (lf 15101206735) (lf 15101206735)) (lf 7986913395) (lf 3506559)) (node (node (lf 1315106069256880132) (lf 909832137216704520) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 135804116164807) (lf 14020102025498824900668) (lf 119858311487578)))) (node (node (node (node (lf 1335431) (lf 138549404860470) (lf 1335431) (lf 1335431)) (node (lf 96218878664843) (lf 127550328922148) (lf 96218878664843) (lf 96218878664843)) (lf 15034163414) (lf 2105535)) (node (node (lf 11476885643) (lf 138549404860536) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 115457848393736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8929278100447367282850) (lf 3309863)) (node (node (lf 10403094675) (lf 10469965852) (lf 10403094675) (lf 10403094675)) (node (lf 15906513099) (lf 15570108452) (lf 15906513099) (lf 15906513099)) (lf 16175177957) (lf 3318163)) (node (node (lf 12684861581) (lf 1080987063388209216) (lf 12684861581) (lf 12684861581)) (node (lf 120410953375891) (lf 118761349382226) (lf 120410953375891) (lf 120410953375891)) (lf 68727597867093) (lf 1008895936393117712))) (node (node (node (lf 4630683653) (lf 1597504) (lf 4630683653) (lf 4630683653)) (node (lf 129753983303820) (lf 14496235583) (lf 129753983303820) (lf 129753983303820)) (lf 1843413) (lf 8658034753)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (node (lf 516155) (lf 1062926485121433612) (lf 516155) (lf 516155)) (lf 16443547845) (lf 3440955)) (node (node (lf 10182981046451145187332) (lf 11543707712) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15906414733) (lf 118758396592166) (lf 15906414733) (lf 15906414733)) (lf 16175194319) (lf 3211631)) (node (node (lf 1237135) (lf 14228062292) (lf 1237135) (lf 1237135)) (node (lf 14564368595) (lf 7748569367438147846212) (lf 14564368595) (lf 14564368595)) (lf 16577880279) (lf 138551552344088))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 1062957271447494724) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1843297) (lf 3293449)) (node (node (lf 11745239183) (lf 11543707672) (lf 11745239183) (lf 11745239183)) (node (lf 1630403) (lf 107762072190996) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3293509)) (node (node (lf 48929945329673) (lf 116559910174766) (lf 48929945329673) (lf 48929945329673)) (node (lf 8191291231262545068174) (lf 114361826410556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107241) (lf 3539321)) (node (node (lf 15100813457) (lf 8265105231896812109908) (lf 15100813457) (lf 15100813457)) (node (lf 134704470204565) (lf 9002983996548232970314) (lf 134704470204565) (lf 134704470204565)) (lf 16980598971) (lf 89620667629596))) (node (node (node (lf 9731907719) (lf 1080980471888609364) (lf 9731907719) (lf 9731907719)) (node (lf 65424633159703) (lf 7231754255613330292744) (lf 65424633159703) (lf 65424633159703)) (lf 942187) (lf 3375389)) (node (node (lf 88520417976457) (lf 11544002588) (lf 88520417976457) (lf 88520417976457)) (node (lf 127008023109831) (lf 7969930269934786052116) (lf 127008023109831) (lf 127008023109831)) (lf 7181262891) (lf 3211601)) (node (node (lf 8043618171440365453450) (lf 123157785346106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 123709085573265) (lf 115462009143366) (lf 123709085573265) (lf 123709085573265)) (lf 7986896979) (lf 117658683621443)) (node (node (lf 56628540203047) (lf 9396019212) (lf 56628540203047) (lf 56628540203047)) (lf 9076798002144061472918) (lf 17249050869) (lf 138550009159804))))))
set_option maxRecDepth 524288 in
private def p20364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79c102420383ce080a126c2c304990c3e16c830e83eb07940fa426183d60982165c2bd05950b2615e82c885d30b5417442e585aa0b921c8c2db07210be616b82f885f70b5c17d439585b60e521a7c455069d198e36a86628da71b5436946c38daa1b0a338c6d50ce106be39581ae8d071cac34146fd8e561bf2363c72b0e3519be395866e8cfb1cac33e400f8d8e003a34dc6c70d3519ae363866a8cc31b1c33046b58d8e1ad2381c71f0e0519a638f86688e1b1c7c38647418e8e1d1237dc7470df5024e3b480928e7f1da43b347198ed21c6235ec7690d791a363b9868c8cb31dcc32c47178ee61c5a387c7730e1d1be63b986f88d771dcc35d46b78ee61ada398c7410e991c063a987008de71d4c37946678ea6199a29cc7630a711bfe3b186fe89031d84240464f8ec2193a383c7610e0d185e3bc86168e5f1dd430b468f8eee185a346c7710c2d14e639f853889031cbc240468b8e6212020d7c68d035d1a1e34581ae8cc71a3c0d746598d0e06ba049c6630125003e32c800e8c9f193c00741fb83ca12a40fd428d857e0a32147c2bf051d109e228842687d3114c1f443eb88a60faa1a8c45506a10c3616c830c86230b64188430b85b20c2a1c9c2db0725118e227846288c3113c2304b0383b22c0a2efc2c50bbd0bd616e82f498d307bc6344c61858a3182633c2e318cd310e0eb8c42986b191461a4c1585aa3052619c4ad184130be15f8c3298070b5c6174bf5858e300a5f8c4b917e90956163825484b70b1c12d436588ba0d92114c1ef045108b60f7822c845707bc115431985c20c621afc45d06bd0d7622e835c86c711741b142a3858a0a8a14ec2c505390a6e162829a841707b4105422f83de08ba1d1c2e307450c2616f83088803116c20043ff88b60ffa1fec45b07f909a60f88268846307bc118430785be0c1a181c2df06050c1616f8304874f0b8c1d343f988b60fe21fdc45b07f5116629f8bf0885f11642174c5d83de3172640c1610eb71c9433dc75b0cf51a2634481ae98ff04f462582ea8e2b1cac38a46b98eb61ae263ec5a505d631ee36f874e98f3045c4994c778cee1d3a28bc5170a3a127a5e2c0e701c600aa175c2d505d52c0e227864508c52bd657a83ad07760edc5794af596060ed41d88af496072c0c1de8bc4874b0b8c1d24c75858e037c6014c7382d60632342c6d50d0931ae0ec8c6a98e305cc2ec838f084d177e2ef829c88cf113c23342f5808e0bd2637c53d0a76127a636c7250eb31d6c3ac4ba5889e07342314af995f22f241d78bc692670b5401f813b18960baa1d2c5950749240e499890291d72de457583b317490e9609683a491cb23ac15388e498d7113c3228463186e0b3a634c2e10a16127a499c93f054e24ca14fc2c5053d1aa636386a898cf048c1d34c6589be136c317425f83d6097a631c2e302460e92630c5df053d317e17183a48cbf1c7c32f4bbd85be13541834bbb97762ef41a38bc28b03033c12644cd899a160413e8481040a196c39842a1858a0a8262ec50b014608ba62dc1db017e043212cc2c704b1316612a8c578a92151424f42e785aa0b9a62ac40d08162752629c4a505d5313e31a85f08caf0b6427f8657189d314601d82ec989f07a4048821a85db12ac17646df8e3e1b7a626cc0b027519de38f867698971b8433cc6c70cf13126246848f0bc9311e2078462849714c416180cf0495311606f810c859b18e41664c43889e19041b7846498830b5425582e8987f02246114bfd89522ff25ffcbff0d2130ee0ef8c3a8d5f057c1dd813a8433024410c41118ec21aba085c111036a042a595cb2b096212b45e74b2b965612a4596428185820a0232ec65d0db130d615e8c34987b00d417446ab8d921a063b986aa8bbb1da434045db8bba176c24f4c3b81be043a214c16d08510d8622e80eb06c130e622781d9186a119461bc6d10e531cac3944c3583b20b42619c5d902e60a32618c3bd022e04f20fcc4a703f130be267805b05f930b60fb8c2b80ee30a6349865d8ec61972613c5410add309639d8694984700bc07980b09843079401c81fa983f155460ec4f70a25306e27c851298330ba428a86db0e771d4c39d4c178bda169a351cc170d45195632a874d0b4d1bbe3778c178ec21b5a60ac4af007e0ef41764c13876a046409e4c11896207ea607c1cd035e118c34387730e41303609e8c0b8d2e19d63a086748ccb1bbc3b08664981319f4395875c980f0de4602c53f0add300e2a082588ae71adc3b9875488eb115c23a456d8ada18742b94c0189ee145208fc47b09d1047608f811d03890d862a5836084af0b1c12b470988ba152c1b24007800e000c38446a188ba0d8232dc65b0d411bae38f86ea8dc71d8437746518ca21b8a5ffc7610d451b9637286f097fb17b428a470b8caa1c2a5fdc00700021cd626382fa8ca7194c39a46e58ca61b925fcc5c915a51c2627b830e8d4f1bcc3a987088caf0c3c32b86a697ef145437ac6ef0ec21ce2129c2c704a5195e32b86f497eb0f5c358469d8ec21a72358c2dd05e91a9635887530d491c9e393866d8e8e19b25f9c15502ae00aa5f8c45906f20c4c1b04bef8d761dcc3b242cf857a0b3a5f6c07f010200aa0fbc1e503ed2fae5b3855516c92ace0328069038929e65f58a79005e00cc5594a7997d62a0c01c8a7897d700c401b803d14f5) (ReplayFast.packedGroup 6 0x28546cd84a7000e0c94376869b03e90c965118d9b142a00cc2618039008200046bc832514a22804196833914a62fec52b43259446366c50a8033098600e40008d79067e0cc41928a0514122fec50340079446083450a8033007201046cd8a231af227cc4f789f513f60ccc19389f9000e27da5fdc34705f51b9610d81f680070a1c0014007868e001c3728bfa8e570d1c3954d9f898e13a26cec6e5061d366e522820f1445317e2c48c5e9b3312dc1ea86b09b2f0b141638d929b2b00d4175865d00ed364e120823b0a0608c2351c6a305d11c4e32f8d8a8df71bec3894d918236193a604cc0902c1363e25d86050b69363636e857d0e62169263cc3bd18f1362e02a80789b1302240584d878ca613a2261cd79058e130c263820b00c227d26c2c6e10d3607e26c1c50b014608c26c0c03303f135fe27f830e9af7128c6bd470b87221ba638586e899af129c66b81f89afb115406c81ae9ab3045c6ac4d7b8afa35aa395c6510e5535e61638d7789c201b41054d758d221a6434a86e30cd21cec18780b106da144a6b4c4b3008235a26b2c08b1ac935ce1f68d7180c60c226b7c469083135b60318101010535ae2e483bb0b4935a60fb8d678d321b7c1744d658d3219a40594d63867a06826b0c5890b69357e1628d5d825a16541344bf1809a2fc2352c1f30437199c05840038006001410d86a504c1256e2f6895a8ccf199c34a43df809a0f7a6adc4b90d61356609d8c0b03f1355e263805505f9355601e813b181607da631c3ed18c5354e1f684d5061135462c1811b0721353e25f83d505e90f7e25f83de9a9b07dc2d28d4b8e621a5a6a4c04d0d61351e25f82f49a8b15f42d24d4389720bd2694c40d1a51350615f85d70d1932be35b86c89363190c0ea8cae918f1b4c30b48bd918e22f44d7836d118922f61b783691179231e46389b106d6274a69fc48f060e164a69ec1ef03da09522c9c3a10801163e2c9858e9a77175c2f94cf180562f146784d39807a07ca69bc1c9031d095e12b82590442082424f4d3583be0e2432584749a6706d43504d31837210ba697c61b0c4e15aa04ec09d012a0d0a614c079185207da173c053006a01e432e82e69a0718dc6814d2d81b603740154c9199220b42695c16b0bae0a32694c14f0b720fa2693c69b0d15097612e8d258b3209e2653c2ab194d348e131829e9a2f345c4ec4d2186f60c1a68fc14d0b760a0a68ec8f518aa27124d9c9b311f1102e0e98164825704ac4e4841511e104ae204840b11f1049e09581270389346e0a381a09a3310444df49b3881e23ba0bcc1790541232646489d906da26ca670c22d0a86338268bc36913653456060810a9a27152c07583629a230a3c687c6bd0d9533ae67582e89a1b140c1164c8d83b23232685c1d50496190c34086c905a11d0e34687428e4f03440e4836b198e1c9c07b46718c82075c338466d8cda03da67ec54b19f93426284822e9a0f01140414d0583a61044681c463186217c2680c2070a8930e631b8c3899ff2f1412c4cfd81d6096267dc36118ba320a67cc1530b7a306267bc76f031d329e0b585d7194e063a67ac76f0be133ce02480c899e3087c12b4cef89c201b41844c8381d6320a676c66b0dc133ae2758ce98ca61b62673c0a3045933960dd810e99c719ec36682d099c3142c35043df87be1ac2645c1d91915337e09a818a99bb0b3c0c78cdb8d061b42338c52f01a219c20bbc33b173505d60ba817717d91a1e0b58686998b05d40bb802a8d0f0aac662466d8cda1a1a3a1c7430ab51cf6335873c99b316fc317458f8b1e18ba66bc4eb19ab194c3494cd38da21ca42334cd1807602ca667c06301053336327869103ed332e15682cc9993033c07b4cc78c6e1192662c5d7051d330e25f86b0998318e465fc2cf0be61cfc3654c85990a156a2a2c25304b215141174cbd89660104172c2e503ee1a6c37040bb810202ec0854cbb859e19f40b24cb98bc610ba65bc13502c132d605d80b5005532ce291856c99630dbc6454caf859e324407b4cad81ba043a655c531192a321c2ad4ca986320d0a653c5f30edf1a143b745d982e617641474ca5846208fa61ccc3908c9328e0a78164994314bc1a74bbf876a2efa084c1bb0211327e2568c9d986614566128514993703040864c99826a063264bc62707fd32560e58c938c860b3a648c66f0da1323e06f8256991b19141674c8b8c8a0b3c644cc3708c9321e369874a990b1d24233467d8cfa1b42213c16d0baa0e3c21347498e521d22641c54b04ad31f657a88ea98e32a8454b83b7154d316638586dc98a717542134c478e7e1cba61ec463187317cc618c73f0e451aa6354868a985b017402f81c4983306bc347467181ee156c338874a982312bc63e4c0f8a7e15a2214c5d508512be658984af16451de61d88ade8eef150412a46c38d861cb23bac0a702151dce2f884a90be51dc62278c0e8ed30b5460c44cd83ce13323b3c2c718b11d8e0198c2c8ec32bd457c46af80621aba3a9c63d188d1d3615e8c388e8f11446384745806a314a32bc0910cad16061618580859b0af416642ed85aa0bb239ac2d51879086627f821888531144214472b85ae1cd238fc03d18211c6e25881f683f307940fc46d5807e30c20f9c1e503e50b4615e82d0843707a410d4465889e119217ec2d705f90a0e1608282840b)) (q (ReplayFast.packedGroup 6 0x39b446d8952892f125c2a6475b8eb6118a6dac1d31b693a2e2828dd8835306a40b0442788a6109c2ea87190e5d3a2626884f09bdf151c6f74e8784ca0a7a742c6330b3e173a741c62d0c5604740a54e81929e236420989449cff01240a54e7d87fa0fe40ab83069cf70b8c16f83f89cf30d040854e7783e20b8c2ca849e9ceb252c1b4894291b739b44aa88da9ce70e642104e7183de07b47154e6f97e60ffa736c413081e2372734c51f1cd1396e1ff8e5b07f139ae04d822c9cd30e1c2b6476f8ede0632606c1191819399e1e084009a0b17544a4460f83a636d42cf860f1a09302660485ce9ccb0e0c2b64e3982a60fa22a2ce390a89398e03882129cc301546ab8dd700ed397e031835e9937076c64d4e5d855a31aa72dc155074d37fe0a68dfe87d716e41f544618c82118272cc4c719ad395e20a899892ab104420a8954898316cc2604e55825207126d9c421072e107a615c0331b0201546154d89803a020a333c4cf1b6506960d9847483471c64365419383be0e1408641918072362433381f682cf06440d1819282c7059c0d28162835306a40c64e53877a32f2073c30701ce094a728c421083e0efc2004cbb8c7e074465d4e4f80b637ca726c0470105392e02f84009c9305f41514e3981c638e2657c63f03a232ba723c2cf14121742716c0531c59391603583f5061126ce68c89b29c8716ec0a68c189c8318f40e9841508cd035e00880d6991b07646464e3f882e0c0a713c0131c4d365602a8d949c7b10346014caf9a3e32bc1674e3b80622a2a71cc09904a5334e0df8106991b19146698c8c9c6f11a41c54e3580420322719c3d1084138c62dd85d09c5b00d47164e2f80c62ef2716c0770cbb197439a4e2b81be094a714c0df03b6043a713c01b010538960d881bb020d388e0ed81a09c43018c1834e1f8afa045c1304ce999d20ba270ec37b0a990d4e1a98df88ed313dc3b44e1b827a00340594e19822e379270bc09f045916be311861d0b5d33ae2528cea898712b42614d678b06359a678cd3d19e1095e62b82568ed312ac3b449ef894227ba6d6c0391b5936d63198db48e9f12a43a74d59807a3562338c36d0ce1341631b8d049957190c6554e15876e38226fdc4d11bf5384e01e81f69c2300ec1754c018956300260fc4a1183d35f61618d7c9a33105468c4cc983aa3322658c1d719611d4e22787529b4301046d045938b7e164a695c2ab1a55318e1e28c629997072c6654cc7839a331a628c2d518a108660f482188e3f079438f4e0f836206ec0864e0d9c1a383c41c82a70fc5383e15482ad0f8d3836411884905561f2a705c4a50e69382625782ea815b0b6404580ad0c9d08a62a282289c0f0c5c072835e9c0b1344269862e9c070794700c64f0d2207ca6dac40f1b6937fe2dd82809187272c461836b135937f631386230b2e31ba69fc01d02aa34fa6fdc501096a127a6fcc4d9060d37de03381c49beb2e5c55080f3159937ce264820288bb117407081c49be307440b048a1839607540e888a093cb113c22989e49bdf150c24f4ded8c461a823a6c6450e990d46068836d0a5e0d426e3c58b0b69144e4fa84f7068a371c2894deb839a06326f4c1cd031d379e39686d3186937962be825e99e7066404c823319e5303601e8c0c9bc7129c274470f8e1e1d525ffc1e50e3e2ffc10c4de18dd61a626efc0110d6137761da85a4926700fc17586d70222045c12f8d1f1265376e6a581f69bb302641164dd78cc21bb2399c7330ca2300a6eac0530ec5374e08d82609ba30d1c6e147398e72373e37189f49b9b06046e5c5e708951d1616d83b10e8930de0ec864505a230dc5814dc988ae116c20f4dc78a9e0e2a25ec4bd0d61371601d80b30cd61b8417447498e92156a4e3c9c506d2271a6e1c05b099e0bea636c1d30c7a118c63685d09b8315f42d34dbf80a6193a6dec4bf07aa352232ac6550db936ee1e082f49b73028c28583189b4b00fc6d28c1481af006c06440d581aa035c3274c7798ee169a6d2cda50dc135e62be811705d61b5c37086dd022219e46bc4db780c60c12150c5e302fa0a8265fc6390baa32fa6dac44f0b3e1d4c63685ce99d333a42744109836204226b5c4a31ad51c3633b870d027610341c84db380b6080a6d8cc331aeb022c27b8d748d671c343594daf8d3630ca6d6c187181b30340fb40ad80e602b26d5c23f04820ac41184da9811602c24fac08b13e9369e263805505f527d627b830e8e9f27d40c3874f0cee304a275c4c709d5368e6d183909b4b19e409d4da387c610722d7c5af0c11028605080a305412fde04584f717ee0c3a6d0c039006629fa6cdc22302f60a6a6b3c11b04c2359c0fb4d798e62098436a82ab0b4d35b6258857d03ee097c6b3c1110d21337666586590d91145628a81f69853072c66e4c178eb21afa5fdc4b3008207da52bcd7d0d1d28b650a8d691459294e0af807894a31a6436f8a23896601041744a098da61d7a503c0431ad91a2e13086b50d15281636982d0940318fc1684935855a24d24fdc48513f312542da49f780a630a24fac3b50af6305a4f9c4c700aa13a403b836d05f5130e0fa8325984a144a003ca231af228c46cd84c3000e285425381f70d26194c4f98325065e28e24f9c4c713df155427444c3948e0cec192ca2d000e28546cd84a71ace28540fc8d9a800f) (q (ReplayFast.packedGroup 6 0x1a2a386c1190e19392e0318e4a9d77136424f4e838c7a118a643cc5d110f0edc1dc8aea90ff221c448838f10fd0a5e04f8297025205fa57acbb31ad22c92502c445136523ae0318df88ef32c6465e8b6e8ec31d8457a83b907562c1233ec0451d050b2661b894a82cb059433e82c88e9313641aa8e208e571cac3bc88ea88c319043a4846091cb037c08348d591ca2352354c4ff0d5208623a5cc871e05156e2ad864303a228143a54e759cea2532757c9370e9a252a749cc8719253a362d8842091db23b447b4e67866a042a643cc870ab535fe0488d7e9cab07bc11e4b33895e2cca727c4b1176136565d883bd15d135d62648cd699cf0f147624af995f212c42598b78993b2eac1de8ae498bb2de45b983bb15bd249e02483cb1d89216e58a8d9516251cae47583b5077a2dc2352c57b0b4d16be5ba8cbd163d16ae0a582788a9b188c30e86090b5e16ac63742b390b6249a012c0251392111422089b30a9a2ea456682b30bce0c741978b8d16e613dc2558c9d16390ace0128d031392111422089b30a9a03bc5cb8acd17522c74256803918661a946ba8b4d171a07bc62e82e119ce0acc3954a5193663c02315c0531c39153601289c9088a110406080bd0a9a03e407f89b31d062b9422289b317520cf45b98b1d007e181652889548a9b00946818e4f1392111422083370656083c302854d136618aa727c025067a2724222844101de26cc5508ba9167e3afc5b94e1d895a1d8a6fdc1f11ca9340e0618ee69a0300fc1de8c109393110470e45958b2a3b72352c0890d4926de01e8a8692ab12b40fb48d389562caa395c6230c3a18242d78d028c572ea45c68b1d0aaa13dc261460591b62e9a2a6c8db172d1496292893688330fb420c440791a6101a292c8ff054e24c226dc1cb1db512462108e67083d101e75e8eae8743049c1d1422b9d7626dc4df84071391029631384d91cfa3472012c3351cf2084401240a1932a3bec4cb40258142152c2a48e791c42020473884410c4e029417182dd004a00a44938341188a39b40ed8605088a39440a58bab15ea213a052ce790a5202842a585491c4239c412185250882189c62b85ab014a39b44aa812b083e2b345d38b81041a2cfc58e8e4f00721a7434881f8814b020406f8e710c5a188c3158627016e03fc5f68d01024e165a050c3350a0214841a084db00fe14a422080ef0c46189c2488e6d1d4a0294749854d1bf237ec1d083ff02562b345d38b97163a2cfc7828b81007208ac116805b03f20acc05086910e562e321d0c07f1bf2189c2208e50814b0d04290850109b608441a08e0f1cda1404294852109221494746822b0a8e038431384db088203bc70e8f0502560ffc1fe8355014a0e8442dc85b1d8e1ec21d0c49f07422fb2782cacd174e2c745a684a703213876222842089b7136c70e810a936726cc68c88f49e07190c1684f0196e63bfe6b48b1c9dfb0ffc0954d6d822e35b22adc6430ab51de63bc8ae29df70da44c74e8d85663a3477d81f11bdd3bee15982651d1932163208c849df310544ca4cdf838e337a2acc6430ab2321c6494e8d8bbe3a346304ef787a6108277ac91b082a2342779c94b082a2362778c8d9026a251205ac21f016a08fa469cebd03a2072c4694eef81860d0a776c4210736107a3b7c5d702d61dbc2f94eeb8186064a764c26904f139be10e82b10479340e2d58c568d87331c3618686931b030c1204927880639ba486c92705520ab44864927924e0a9c4c642318c5a18ac28282311d92026c0e2440f8b3e103c6814ee986d6263a773c2b904813b962918eac9dc707bc11d420580b60812770c633082a118a5f7cbef0d0d3b4631f8ed09cdf39bc09548ab83a2071c455446783b2119a76fc73f0bdd395672a802a9dbb04b41d34edb8b76391a76cc04301053b5e180806e83bb077423a44978abe125a68cc9b31a32104c4dd4ed589f2130a6e9c57d1ba53b4e15b814103413b4631989a291db23b447a4e558c5a18ac0928e549d9f0adc1204ecd84460292765c1df01c20dfc0864ec9813e3ae2763c41510a9153624984990a99124616f84909d8b048c0a5490985522422248c2e109223b0e070835e933f18f431f899e9c8f18fc72340dd81ba01ba760c62304660a7c75c4ebf895638b275ec1d9039a074c46749b7882610344db4ebb91de23c420288f89d7314141184eb783be11d275ac4b71d113ace25c8e889d63076c05f81069a3b13641814cd38366334a095c12b1a3925b60a7814d12d939be73d8e6e9ce706cc7394eaf91d2071c4894ea38b163a8a756c1ef047d3aae061810a89b7134426d8212892f12d474444918922125a752c62d0c4618ac30e8ea4812b025c04a81c49d53019c1834ea7870a042a752cc65041533960d88ce49d4739dc1f04d199a322752750c02102953a7e1cc841e9d3b06ec1514e6d836639b25f7cbef1a753a6e20981a899cf1414673465b8cb61d4274cc633038e104c09a859f1d1d311e2ea8c4691db0da4476495592aa1002680c49d0936099c1328d0100553a5e3f687eb093d3a5600f83068ae715cc7184e93891e12542a641a9826a074415682cd0d9a1b4433d868303513a466fc84009d1f05342dd8c089c2f0a7470b829e9d1b05ec1164e73837e043a736c1bf0219255673983fe91bf0e641fe48db91b6237c4aa895691b7) (ReplayFast.packedGroup 6 0xdc41898395089a0e7c1b381ad089e274c4e284bb097e0dc42cc86110356069c30685ff074a0c2c4eb843d068629d42f78a5f1236029c3b683b90d06062a226c1ad06e211344e285ff086e16d21cac39f06e206b430e8619138a0d9c18983d106ba10641ca439f88660dc6228844f139606b43258451139a11644e285990c2a114430683710806173c3af86d31326069c30682d086e3116422689c508a2264c2b484bf09760e7c1b885b313710e7e4e285990c2a069c3068555073d15a60d68649089a271421f85b488b311444e7444d88a211344e789c508b2113420184511326185430685990b9e1d7c36981a705a111660d684590c92192c2268487091e13c421f89c50b32185430884510c1a26e44e789cd13a223cc20985cf14e61d5c2aa8ede88b33cac226c9c50b1206b430e861906ce0c4c1cac35d1e7e1a821aacf3b06c506b61ca8355035a113c1d2c43713750e561aa8f2a86b334e401e811718990d5621f8f2f035b0d540d68453089e1a9c4f3845113c20d641d489c50b32185430881a70c1a0e942878d8f0bde15d42c385890ed61d943ac86bb089a2494189833b068210bc65c81bb131211641558ca70ede34ac4f1839507720ecc2e58a6509ce3c7a226c451089e114c22643a5835a114c22786a713ce11444f083a9138a166430881ab034e0d9c37884bf096e303c4f18313087a0d0c49280a70e020a94155898902fa32e41d285688e0333dc62746f18752271435381ad08a6113c4f3845113c2166430881ab034e18342da8589062610f465c892513120aac37888fc8d4f11442278453035a10ec4f045cd82fa15a62f1829e889b10f44f04359835a27941aac433138606b61ac8451089e272c1aa81b506ce11d4201835903590e7e1688a090b990d661aa81c3089a27141ac8f0d062610cc21d83a9138a0d9c2da84bb096e15a44e284bb097e113c4e9830b14be35a4510430b938a12dc25f8555061629721acc62706aa06fc1ad8401073e27142c482e306ce0d6407480e50752113c6c7843308761bfc2da802b097e0d0c062894a86ab0d5435383a908411bfe245849d0b691a9e21986a68de333d464c46a786aa3cac20181ad88a206b44794543896e16d20d6c451139e27142cc8615034e06b43068c09026a110c48c439588a2114c52a8a5b1406046c1ca86a706190d561aa8451089e0d9c4e581dd0882114447989931232274474d89ce86e30ea452f8a7507720eac5088c6714dd0d561b38f4106aa0c4c1b84355938a0d9c1aa85890c4e39ec2a1854713be127a1b8c9c5097e12dc698830b14aa0dc452e430b8de20c2c5348a1b0aaa1c02378c6e30dae1bc437f8f151446287a698c9c5097629221aac6271e6e0ff41aa8dec93bf113c2198854938b3ca42198455089e27144d7439d873a16fc73e49c59e52293422789df138a0e5c4dd843b13ae167c4ea49df88a6113c6988f29149a3ce479a89df0b3e27926f6c1b9037e37b42174d319e523ccc1b38f371e86189c31183551a620ff27a1c3671e523d0c0df8f409e870d9c7998f371e520ff43108f3f1e830c4c3504f3f83760d5c2174f3787f60fe40df862706c53ca6795843f1e56110452684511e513cce7998451089e3cdc4e54f3d86ba0d7c3138f3b837e100279bcf331e6e113c21d89d69e73114c227843b13cd3cde5268f370b3e3ccc22789d4938b114c22789c4997305f465c4f379e66114422789cb086e3ccc22789ba9e6b114c2278451086e2782799c4331386293420b844108a210cc7944f3188a226b2797c451086626e2796c53f0d413cae228844f13953ca64dc89d10b3e273a793c0e118b53c9600b802702953a860098ea09e47134c2df849e86e315541b843cd809a0f343584a679e3e299a025c04b0d613c860dc83fc9e3f00ec1868f1d8dde0ba21b8c455089e0c2c1b886ff0de13c6e00e814a9e331144227843d0886272a78ac455089e3c524e1c45108a6270a78bc34113fd1c161948a34861b1154228830c8617115422884f7061501de03b86610e090c36045830c9e2b15541b84f13824600aa788c44f08aa26ba17cc05505f11c0622a844f0e01097e2c1825e8d530ab465844e183d21aa2036c06d09c12ace559820a89c313841834d098b820ffa14ac2951a11038e07182549a9b12c46a645918b2216343174f0f8b7e18bc2c8840081c7038c117470194461c041b84bf5977a1354754806d17e91c0638086da9e1b161c2c2862e9e1717542f74665896a13c2309c5b9081a17422aecda90cca27d21f5c64b0ae101f60a7840d07d501ee309855c800301f4000807a9e13012c6ad4f0789ba18ba77dce0509e12f1669e802b178a018412c425b83da096a76ec1d51d253b4e0ea82ce9923324407b4c9d807a07dc605813693f312ec4fc852a990f123c2784c5d990e327462e4e9589263a523f6c7eb0fda00aa768c48f1d513b1e241848d0a55388e18480670d412e865d08b7507662b9a2b5c1b5037602fc7118ed3028a34b209fc6230c3215aa09cc6230c3215ba002c13f000a04e2700c1e500a6380275dc2df1d75348e0518d831a4600aa75fc9d7132a0ab448d474f806e1d3a493c19b124d234e28788d29d7b18f476848ab839e22aa46fc5bf11bd267e31d899e9a7f16fc69f4e15806a38522c9c1550b25380e01e8e02815b00bc056468b83d6)))) (q (q (ReplayFast.packedGroup 6 0x298457d819b0686143c1a4888d06d2224429187f886930d24212886303161ecc3198f0b0eda1d94394868d08a62c0c41f441b883610f442e87710936122408a85b505ba0b8c5e3841b05c20d9c16f8bbb0f3a0e3c221840b88161be4426440b822a21341b382df05c20b8c2058f3d0f321eac441479d86ce045416f82e105c621b4221840b0df23cf4446879d0f570dbc43f441b8936122408a85b510ba0b74171841b0ee22f1a20dc2dd0936122408a85b508360b841b382df1776076442e863d8ed614d616f82e105c63cf440788750fa63a643da441b86960d9c24d8489022a16d40ec885d0052006416f82e105c6167c1da883b197222541c7888b1e7a21d40a585348697126c24481150b6a0b843ca8b928407062c1b3885d022a0b7c17082e308363cf431e86330406114c446834b10e1080e42e863304061eac40b81d31e1630c43a9420390ba18cc0c581d90b761edc3da820306970d2c6238f0a8f6f16ec6da463d8f66226c3df88210c7a074c747479590ba1dc62cf88628ed721441c784ca8eb71ecc1708bdd08d22f7a33fcbc308d22f222cdc5bb0b9d10e6012856e83b3076422184390f9d076608a884f10ba166c42b81d9107d103e2f8876b0eb23a120ecc5d703b2103a1cfc67f073e1d1a2cdc75b10c510e63ad88630f9204543db87c90b360aac42e86330bae05ac15f8115038e268c3f087f31006202c43384390816033c3ca44398f660b7c17082e30ee221ec1bb84331e7a0d7421c852d1831202e22a8a568fe704544d181c70f662fa441f886718d6332c22a887b0da206bc3a08c288fc31f2408a87f28f93060424d8489022a1d6c2da802905ba0064171814b0e551ea61bb884c8ef70744781475b88821a7a2cdc85d022a166a390c62708011c5e08a884e8d3f19cc42b467f871e38e2339c7b3186e20fa2cdc5bb102515fe34685bb101514d61a382dd05be2bec1d88aee88cf379c23344e18c7a2e92231c1db017e239208ac4450229114e2dd881a8873114c2288880822b045421f885688170b7c170867e84070b8417184e0822b218c101811485a70aac63942038f6618dc0e684630e5a1b4c665883e822b045422387a8822b045422387e0822b074c43186370f661d6c43181d30c6e1ecc23187250eb204542058438822b074c31b844f0f660b4c35c8115040610e40a685bb1bfe38c468f81610b9e07ac08b84a30992014c0188c130ce61a74088848108c637cc34f87210a6a350221cc4470f89080e2bf859b0b9d045635c87b303a604540b0814d101504563d981d30c6e113c1d4803108c61c843968203022a04f433981110872214c0b9880b0d3f16ec6ff89e50b9d10e616982e105c632e421c87c90ef61f140b78dbf1a3d080e38b803107521ecc17082e318a6214c65c84390f9230e43e28d410ba237fc38c8d1f0492131408b8051040604f433b869e989b05344104c398b761f1252bc53714ad19763d9865c8eaf14bc3ab4c0f894e359a3d9cc0f0f66215c20a885c981f10fc607884e985303443ca4c0f8f66104c42e4c0988861ea2413c6ef13e91ee60f28039011633323d7c1e5095a13dc69381f68cbb3bfc16e8b72864b00cc256832503ed01e632e8078840b133c102476188061d8237cc37905be0b845f1467f86f63b0a2cec0a7031d13863dc8cb90f5d132e17082e3104e32e4429430b855605ac2eb82bf0c6a14bc1b680d108aa063c653830b0cfe144435d86f90d1a16743438ca106a2132c2704bff855634ea5f4c54b05be0b84075836497c714fc1ae49a3829a204a384c0eb0e1125ee72b88e69227244c4d1868712f5103e154840e97b7243c4cd86c312ed2f666878cca97a733bc67e8db6977333f46fc8258969f0dec19486a0966710cc1d34b018b220e9a0bdc17b1d990fae58083b317c10e261c483ea95ff0384775438181c20e040864a75839a30e2539c53f11d529be1588240881710540a6840a94d3149c28d849e94cb09cc11d4a5d8c32165a52dcbe315fe2f6c5978bff169d2886215844a943f360c1588d22941307d4261869308f6361a501c1df0219279e1cd83e093cb15f413049e3894a1324674470d8482026411e4185830a045409e46fb8c36189c2b843af875e1c321f4cb9d172e0edc5b7434f81be09620a7c5b9081a053c1b6852f01a20d3c37d83e893c310ac2ca49df891e121c27847138e261a620c7c16b0556063a4e2c53f06020d8a100c013008632920f3c11103ce15f408b84810c9e08046f249c387ba3a824c9c45b19b126262918925818e3b3a47ec58f04d11dbe3258523070615ba3abc36d1d251d0606f8eea8d9f0114789407b8c761b3436787590e8201ec2e847198582053433147118c7205b46144701854e32540b58d108bc3178474345ef895a17ba0b1c1630de30744671425f8236097a353c4a703e9192601c8d66815f0ba467680ae8c2b124c24584f08c2312ac25284af17d118362528b328bdf00e46d843a5874a2ee22e5c48d090a13c212dc1ef04b516ce163864b0a8218ba2b4c623053d152666281a088b300dc0c380b2889b12b41928c3283d307a4044864e877312c46ed86a4874b2f641d88bd2873f1c6438841ad858e1524317418b88aa06b40c58f30872b15ac62d41ad886606b21b8c4d506050c2e67b85f0835b3c440c5c9c506ce113425d84b70ada) (ReplayFast.packedGroup 6 0x45c2be868a82cb07440b242cd859a0d0a249c6230ae10e7e243839e891703845a7439d855a1c421c7c48f0739026604c838e891303a44e2446780721c6a229c4b30c1910f60ea8f02886b115c2d942038132080a213c18b147510960c58a588837062c50e440f831629aa1f3c18b14c50e961608e42873f123c7514395838e32621c7cec11d150da62948d02869b071c770434b8c7e38c2166c43d0631073607086a082630734224813084b7105472081610e4907360e684410261091e355824c848b208c0b587ca839b073409885291caa073616681f103de04c42ef81ed0fce1f043fd816b039a096c1ca8b370fca007c1228247089e0b0c14586450fd1096e0f881ef0262177c12d87e8859b07c40f781310bbe0da43f4825b168d0a7636486810da20b0c06781d50b020a3613f81ae82d318e47698ccb0f0903ae14680eb051d059e0198e008263008c1c781ef047a3b8c00f82c303e204c442f8639055a059c1a68e0d0f4a1f7c3e1817d053a0a6c0a685bb065a1f642e9862302d206ec2288a570fa20ce4350413190be07bc11e850f1dc618e40988167059a1b34365834b0e7e17ca1a5c1f103de174c2ea85d7053a1f1c3d68805106e20bc0b08435082a20c20b3c1d503a21e0c05f87a4826307bc11e850f1dc6029c66586d10d961a0c39f81f102ce04c41a5439583e22d421c7c7e906d307bc11e83411dc504c60988d2486170d0411d40038b06000c6b3421783963302075c2170999032e053838e803f20040f681ef1c56007a013c0c71d59007e4008027003e032c1ca838a8197200406580eb1ce20c2c1cf836b072a1e82075c0cb100203ac0f881ed03de39c469e82530c4606ec15187870f1a322c152834d06d103ae41e80cb01de200401383a506a20f9c075440b84f61f921f3c1f103de2d541438b4a874b0e5442c40eb9002032c07581f103da07bc69e877704a6188c74e8834873f009c0f681ef0eee21ca075cc8b004e07bc15280eb10521f9c771823d014e143c33840cb803e2004013886f072a225c297845503e207b40f78e711a7a094c3cf830b0c46032c0dd82a3103220c442282c103e207b40f7864303aa2d545a58b3d05120a2e145827b04fa30621cac1ed03de1dda185c01f1002009c1ca830b0f3d0e5600f8801004e0dbc1b6886e86d31e343c582a70f090d466588c8b06170da43c8425b8f820a9c3f340eb83e207bc14d829d0376188c12d402781d6152c12d401f8886007a011c49d091612642498e96803f20047388d3d03da33f40f7877704a6032c0da843f03e206ec31182a3037e1874296849d004e007c0118017072a100c2208433074e0e94205840f06a2029c0648341047a0a941cf8877111220b43bf87d7061622121cfc8011a7a07b40f7877704a610fc0f881bb0c460a8c296839f105e0f9c3e3439f88aa20040f681ef0eee094c065843f057e0e7c3f1889d103e07240b5836d02a619b21cfc2bf08aa200469e81ef03da094c065852d0eee175c1cf887910fa1f5440881730c6a072467c439f900207b40f78777073e1e043ec888f06170724185439f8e8e0e7c0b9871d0f861a1469b440f8f121e2c3cd8793073e1e5a205c80d10ca21a4414839f10d50d4620583510f861f1c3ec839f0fa90d461a8882f07cf2014415883510720b042de8635084d0d46245849903de103c287852b04760a941a8881d111e0e7c43e435183921d5c424816b057e072422a85d70c6a2ffc3b687650dfa06bc34683e706a1103e75687f70fca1fc41cfc5bd073d102e444882d0fae0aac0e4840b1d5a1fd2205c8850a1e1d5c42043a58c4e3a421cac475066e1274245849909260cd47568e96871f143c756434d818e3b8a16fc2b903de14a411e417d82fa0b7a1a5c5f70c1617d212ec019072905862dd814d0cf61ae43ac81611bfe173c098825c86930fb467742e3853e0a6c2848dd880fb184c387807c85c312cc2528b1e85bf07c40f785e305450b760e581c90f190a563228466840708cc14a41d9870a3aaa08ac4330bc900a615e816d19b9006600c87cf0f662174014885709c21cb43698c35107d006622480188053110400cc8630692080c3d9849b091204542da80190e2e21742cf81d905be1d6c01482dd069a18cc22a85f10afe1d9216fca7708d229b216ec7b305ba0b7c17183a508d22f420ecc71710ba167c319867303b21ecc17082e31066114c65c888d0baa103a1a4c67310ae197441f82ad08d2217438b859f0c66006424d8489022a16d43d982dd05c62f0c5f08c090766074474784430f89080e2ea81d9099500a634f87a90e2e217401484430a6900a638b80190936122408a85b503b2217417188630ed6167c5f04019822a213c1b3849b091204542da81d910ba0d2c20d82030f2a0d2400c83470c7900661d981150052006416f814b15f50d2642e88630c660b7c3ca849b091204542da82e317aa0d2c1a38a7104060d9c0ec82e10a6a132c42687cf10a20d742dc852d084d080e20d885d0886080c2cf83bd11361efc3d981d3189a32043a942038936122408a85b5040604c417182dd0e55080e16f849b091204542da82e306922f5453887b317ca10f4221836705ba0b84582819b0686143c1014349887a110c20d834b0936122408a85b510ba0ecc1a4879d071e102a1a4c44306ce0b7416f82e1068e)) (q (ReplayFast.packedGroup 6 0x15ec013449b877a1b546258e0888ff104c65b4465813e071222dc5b5045e16142c385610ace0972117cc870b6907d625681f480d708bc0354457845e18f2205c22f16010e8611788fc835b08bc0d64375845e0e821a8c22f1e1d0b7e1178efa812b08bc04a42d3845e1642150c22f1e190a761178ab2851b08bc7024287845e163a093c22f024d09fe1178c2c84bf08bc632411d845e047212ec22f0c5d071611781c480ef0d1c02a807706e90936117806b060d092e23d830e845f08bc6e48a42848f0ab4645421b986600e410d42458b060982117c45708b604aa0f9c0f31855078e01989f6831f12bc63c418b8a3215ba0c4cdd702d105f6010822e82e70f940b486e91aa1000e143800282d30f94601415183ea1a5c34a87310e76044e2d3847f17f9032e065892081eb00f466b40eb8cbe191206cc1d1195e3b6c0a681fd09ca398c65d40cb9212243a055c2a918d502a628c851f093d016615b825c8053134425c8d1d060e237c6ef402782320ecc1c8402384d209ac150401f8a621562007c131001e007c3d182b90f0d007e011800f003e033c09882a505860adc15882b9004e20e43f181d502d600a444e829d084e227c31f8ed30da206bc24d814d0f7900a60b581d5003e033c09882a5058614c43218c950d921a0435d8581049600a44498451185e0a2c40f402982620a942198cb11131009e09882b91091003e3c7817d01b2008c007853f0a46109c603876f004e3ab431880a7107a05a400f80cf02620a9416786d10cde03d43e6802905622092014c68302620a9400f82c302d637a40c481af02b61eea007c02301b20d1409882a5056e0ac400788470fba20d40ea8639059e05ac2eb86d10d961ca4341873f0052223c2198897160637ac2f883bb086e21f2014c639059e1b2c39f86d10d8e175c1ce842919821dcc60e86f5048d003e098802301b20ac415b8345054a007c00787c71046325435486d10d9220c436386810866092c41786570851003e31a801f0a6204c401180d902fa0ac415b80cf068a0a9416185d70196003c0ea8c930da21b2436986810b0200a43ec845102e60a343e14029803e14c409882a503aa324c36486810b021b4c36885d70c6a033c0b58029084e007c161828d102900a60b58131054a324c365873f0d921aec36886c70bae18d400f85310586114401484290d1a1dcc02c82d901d5003e31a801f019e04c415282c303e2078c0f6877d0f96091442181c908a2062c34186c7035e063c169842918a6044c05480ab048e1bdc35a869b001e07cc02c815104be2c22123cd7f13ea2fba0c5c5d70c6a007c29882c30d5a1b0434785811a5609f440340cb8c6a007c2988131056e0a94219816901961ab436086d10496160464982df1089032e09882b7086605a400f8531019e0a94394818b1926032c123418b98862112065c131056e10cc0b485d70c6a007c29880cf054a0b0c64986d3049a1f6c0b580cb03160a3440c40cb8866032a126c36f04fd05f61b380d902620a941bc8377081609340ea817d02d10936126889702620a946458846849b18d43f5824d0e52119442a424d82620a943688c93108a04c415286d11926007c06785310d5a093412586c10c6a0b7e227801f019e0b0c09882b705621f2c41182451a560a2c403429d86f20362146c28d0c2d05f60eb84431089032e44b879f019621120b4c1d703921f6a06cc13101b20ae401140d9826205a415b884b088603643c7836b0ff505a63e6885f0f1e212c098816905621a2a0b4c78f01b2007c29b818b02620a9441e88250c7205a40b586c9053a350206cc17d01b204c4152868506a21e3216ec1ed042509fe0eb86411911036600f827f019e05f406c853102620a9416e87cb1dba26c428780a71d5a1f0216ec131056e008a13fc0d90f0a110c3cf40d9803e05f429885d50d0a1e443c582df0f4618d40b5801f01b2115409882a505ba1e3416786d10d9235f43408d41049a09fc3c442df85be1e1a342c6850045032e00f80cf0a6204c415280ca8d0b20f4098817d054a007c067853101973b7406589b08bab008c1588130881717543cf417d82fa102a2eacc8b0f190a7614e88088817215441e8131054a322a0bec443081621cc342889d0fba1754447817d106a175c0b588470f42007c29b845502620a94161863902d21b24346829d103917563d087dd039204c415285d5108e0e7466080a70a1e3ab43fe468588160b7c3fe440b8882102c34287868d1704c415d817d003e0b0c3fb87c10ffe1fbc3f484510baa05b466585370c721b24346829d0fc9102e2218685070604c415d817d003e033c0f881ed084e2cf45aa87f70f821ffc3f4840b039200a2342c1ef0706148c5a58b191daa2e6a035c06b1bed19ce051850b045919c6074802a8cbb05b462981a319950e4e08c83928c8b00c4529463d89b23c1a00cc019143d187600c8a688c27006467f460d80321b3a305c0191e45152600c85488bef00645e2456b803215aa2fac0191bf5153600c854c82eb00640ba45df803237ba2edc0191bf9173e00c8cf08b7b006469642578032095a2dcc01918ad16ce00c8cb48a2f006428b457f803231ba29ac0190ecd14b600c85da89c300645f944cd80322fb2015c0190055127e00c849e899700f42be8d4c893b00dc2ae449b82621f9415c881e8933) (q (ReplayFast.packedGroup 6 0x2be42654785992e1e123f7c94711b210344a747e980821fa22adc9d911f2156c4cc47ed9bc2300a3f5ca6f1b050986246848504c102ae4cb89db13a602ac4c047e9807200f455b47e7932e0a544e944cb899632f41758b231b1a2c3a1a9c06306a50b263c982c88be3061c2f847e596d22b741de8b5a8fc72d8c566818715c91aa618c86a88fc32c843efcd6916ed0f9658e8acd07ca2e32356c6ad06851f7675f8295121d1f6e1568976825b07bc0968d5d044600aa154c90b12460aa4488452b890e14aa3cbc797126d1f6659187d79ad22de23eacbc11ad22cba3e9c5df06c516e62dc8258806f1f3c561803715bd1f3e6b487ce8fa32c646b48b6e8f9f00ec55c47cd865213fa3e1c3b1163515265618b130072152212fc43308d6312412f44ff8f8635a45b58b6d16722dbc27f8b488f972dd46b48b1e8f9309d4120454996262d4c6078b7082f304c42a440a982f202a224dc03f0935166e31f859a8c2734f4309439f892a0e7a12bc7c704ad14d63e3853482f305e400747c79ce2003a3e2c487074d097e0fe825e8f730b643dc474b8a621d2a2a6c1310a991f0e58a8b17160e2c6427f8b0c8a1b0e1c007850c84c3125413047c198ba1e22265cb7916a62c4c2658ade86330d0c21b83188dcb00e437247bf85a60ff23dec4031df91eee09481c48e7b36a439e8c1c8f6f04c42de456b856e15ac75844db89b626523d8c9951d7e1eda0b2c83d101205943d847b79982275a3dac9d7123626545ec891b0d0e25fa2fac62d0be91ece14c82788f5f13841fe452d9916032c156851d854e2612286c57f0a190e1e28e8211070d05e60bc80c31dc90e1e1c3852c8a3b0e1c28e47ad89c20fb403747ab824e102a296ceab02f1147665981788a2f147432385170a5a264a3cacbbd1c5e32b2363c10501fa07120bcc38702f114f6363825c887307f4003806119ca01a20bcc179041e15b41068e7882f305e41c3843882f30e1c0bc87950422345429e43818702237229ec8d90713253c49589370f2e03620bcc3870ada39e40bc81df0f2a0b221c0c8d711c239744664179870e15b41a08c750f2a15b4040807f01de04341c080db1a1a39a428c81790a7a3c143c187ed1a7e3a5a0bcc56d18ea043429080db1a1a1e54249838911b2253c4958951126e252c72e80d911fe111c0bc47a992960a5449b47a5964a32f45d947a3962232f45ad478996e632f458e460f8c1e31ac3c444398a4210e23d0c1cb05a11e7e155892e8f3b0a9c49a479b852a255a23fc1c708fd1e660a08145005505e6152878f12a205e415489308f2f254415688fe8f2b100c69a8792859718fc16546f58c421bd23c9cef3129d097e003825e8f2324dc646894a8f1f254446c893711fe06a60d4894485930b2449b478d92a224dc47f839d12911e2e16c87ae8f13256446e895712a63a6c480460f927624fc46b89410c1e24e231bc637187905960a6816484ff04740a5415984fe05623c3c2a10b691e161a88d09093d1e0e20f8717887e1072271c5c109c505560aa87168beb17d401581270bb51e062138ac916de28dc5ce8b7d15c2015c5aa477f8906123c2da477d890a1dde1e786b08ee7105463644ff89fe1dca2f1c2bb04d6178a3b9c091068e36746e8477195622f9c5988c2b17ad1dbe58e8aa1174e30ac5c040f5899203d23b6cb111ad22d6a0bac105020204c40ba8d1a89b727544b784db123510e63238438894b12942508b768d672bac56d86b315c51dae01f8ad68ecf0f8c5b98b7916a60fb43b2c6b316e11d6e4748ef913411d5e2568e4e8ea72c3c58d86b316451d3e5ce8b550d662e523a3c8fb11ce23441ce88f28e1f03fc387473f9cfa06fc350467f8cfe2efc578469f850e1a7a396c1bf041e0962392c43319511c761a184331b711c6e1de8da48a1b143424f42a385460aea38bc39b07f51c4631d85d08e1f03e408e84cc896712bc25988d3166918062e58dd88bf712d43328ec70c0217ec16f470b84d609cc09746fd89aa342237cc62903820ffa37ac50d0c151ba60a1802a8d67374c3598d508dab3bb409745e38bc63922369c3170d411aae0db81c3020d0a8e13582a28927186424945fd8bfa1aaa367c4a7193917de00d85f6860b01ac18245f7802217da363c9930b82127a35ace9f08411ab62158db88d57180c12e46a994420d0a34fc2d3025d1a3622b83068d17265c4b889d9195e23da342c0311cc104f663b813c8bef00742fb465785420a1c13c402798b2009a320c3b3197905660ac81c48c7b0d8445e4121824200aa31ac05d1cbd18c63188abf09422af2318c4a7095a2b5204ac2c504c60254015462f89c210022acc1b703860432054c4ed01510dae1b588b080bf017c2ac80828be7186c313856e8be300dc33b86691c3517565b18acd17562ea43a78b9e86d70dac4a14591891a36aa1b5c36b1295163e2568c1d184a07da2c1c4e107f511de01c8da8861f0c3c23b81f68a770b5c16d8b7e831714ec0c5429b85361492283c5070631159e77488b887cb022c10d416987ca04642bd870b02d115761a3855c8ac309ac1204409929e251c204894a8ab3030c736426198d2140c1a1406980d201940e24057895e00ec2be82d7022e0ef460a818f09361b5c36e81c71822060c08887311c3209842d3814d0bae18cc2f98bef0e7e07a402b86888a6f) (ReplayFast.packedGroup 6 0xb603484b5005a08ec1968339041e13c426a84fe805b0644007806905be14a425a84f1091e1354269876d0196088c22c80cb15f21f6421f841d0d5200b413c88130e5500b6142826d0b9a319c200851d09c22c4c5b88b53005a359a28ecd690f85140e1e48d60892f10fc3544459887e150a18fc8ad1a16241216fc069096a13c426984d5091e0644780843f0866396c11541918322030c034819104720ce41968131096a14720c8c52900d212d43fe864d03221aac0858cd3041e172c278861505be0c7c24784d509a60374210841f080236cc77683c50bca013c2de87fe832314a403487fd080612d4287881f0752083c278849709aa140c11a825508b20a943e78275056e015c29a8af90321140e1d487a30476111c281821d019506460c88b12903f10843fe42319b0608c2400c06701d91ff6294864d0ffa01a425a82b109e2125c2698f01145a26cc12e843718911ff67338069026212d419483350a3b13c424784d50be214723e9c421103d064665e880103211e0614e82128d6f111c210462f840e00aa26fc2651b25118e5838cbd167111665a48cbd1619082e35b823a80d301a413a820a80d3082c11c80691d4e116410582350472143c231821304d635dc02b8b4915be2c4c54b8b6b15862d4c04482d700aa045c701446384e6082a02bc2a504e609ac3ec8d691572284c50b8b0f15ae015c58a44598a52082c10981fd0a4e08d40348253190608e4152827304d610fc28784630fb20cd4412878086171f642e48ae705bb2c7c7298b748417084c1a0820b0976208429482dd00d2110c185823b04ee35dc3b6804f0196088c1e885b51ac210742c2862e86173c0411d82771aee1db402780cb044610fc6b085830455082e03481d900d2110c4108d77061614a416e806908d210fc3b680cb0fb2149c20e86a90416123c26f87d3037e10042198c670ff9082e30e820b04ca11623e9c7d10fa62096464859f10190c2e1858237104214a403484431aee0cd421f87d91e021db43e886a9076e31c45898b7516d607cc561482180d2110c41045938b261872410c52906161ade10e874a88c726444de88ef137e25ac6578d1f0d521adc23186c9087a22fa400c0f3152d1f6e5768d5115e50e8601a803f150501a603482371cce0e8231ec6a90f490bf61f182fc874318f403482350a1e14a43ea83a90f460e84281c403088e3afc41184070fb620021d0c069046a08dc31e85290faa149c28183350c9a3c041d487a3042607f400381ef1aee111c3bc812b019622f41d082231e6e208415947d58842294231ec5290c9a01a410f82c7046a07bc10982070412093c30e863d0292195a31ec42113660cd4194863d0fa9207e4d987d4902b065c29e47e784c6364a034c34100d11d2e065876c80d3399c03445358fce101c400881e80d31d2c210806884a7320c03685351da2094a3a5c74b04ea08ea3edc36f10291d2e034823b04e61f6c641841f066a084c6bb83290e951f6e1c588bd0fe51f3e55c8cbd1585147645e87d088c306ec0da81a080d308ec034827304ea0e5e4d987c080d308ec15b8e6703c2101c532804f042607f4003823b05ba143c28e8d7704ea0ac41f0833508c21f0445e812b072e0e6c0348e0700551476109823b0486320c104827507c2187419a8329073204ac45e8a5a88571f3c65e842a8197032c28e87db050a0aac0654823932e276c156891c90430f2c02748018fce0a54400895c903f26544b08cab12351d2e1df8f3c88c31d2c4ae8997132a1b14230474b8e9a274c3a58960903b107c1e283010801118629884608ce30394338481b9a9611e240cc2ff09c5205e14c83fc902b30dc45c4197832e06540e247f1922e264428389c10d52072c21987f08ab7258c4ec85310ab5204e2198594902317246ba407b80f61dea407c4530962129c5e6480d9196276c1b689b4901713840bf802b0802019c0e2451d8a3a266a2d5c61b074114f60088f1a88b3004400e85aa87431884313853c855f061c157400d801a116214cc6210c4e18a429e417d8a120a640be83a080f300d403c463798d618dc45d407980a601e2323c4ad03c501ae03581c5049a0394015454d8c8e15342b7446595822d7c0798a948137026c2324809802a38d2403cd3f049a0c1c00d817e900b24ac292894f1db624da3dfc1d51db503a60ab80e884b72ad40798ae083a7074c12d47738b761dca074c0e91dad159e2b389948c171bf424f860b0f7d200e062804e8ff312e46a4432589ee0c921b8ce2306e11ba648687f8851b0a3424f45a9997a2a22034c01b02fe01a22d1c11d1cfd11e62d484790b4505260a486e8900314c4642475b81be39aa362c97b0eb517c62ef835c855f17c436282ae85a33c0c168899f13d51fe63fc897d0556269a283c801137510b61a1842d0a0d14ae24a852a855330dc05042a7854e0aa44ce82ab12f1197648d89cb0cba275a400cc3713211aa64c889c1055a245a166c2cd0d510a9e15482ad054e261a3ffc17b00551ff62ca827881eb172407a45d99a1e17623fdc12504f11fe648689148fd31fa40fb47bb807e31fa092c1250f751fde2648b3a856b14a411f8241056a360a3fac6ad047d10ae6758b1e874710ac1d141cd9b6e35c42a381cc8fe72dbc58c8b9d1ca62b823f8ccbf137108c61af835d1a2606d40df82308997))))) (q (q (q (ReplayFast.packedGroup 6 0x189c37a409583e2025211ac4b708b5054625481508447235c14a88dc843f24a414a892c82fb05f412e421d84a239aa105c61b053107ce10f862e8387070c31686a083c71a841af85470611073631a808280cb0d741af80651d4906965d78b23170e2a9c0f98ad283232b845ce8a9d16322cf4258815f03c5031e1fc83fb0c36069205fcbf9159d015e10385ce805b0cec00fc02d042200b402b807f0102007c13b8275018e02fc0ed8178818f015c061801f04ea09bc13b802d00ae14a425d823b02620cd47078e6d018e088c3a540c7899a140c097405783220cd4063801f04ea09dc02b8461088e0ca4221835f117a1f4a0c8c335005a083402b82a7005a389c00f826f04ea09dc19a80570a52082c6c982850eda1f4425d8329032235840e686a88323003c2d6843f0be222f2096c4730c99007e016820d00ae007c11a83350f99007e00f844708861f5207ac0151b11039e4078453165a128c594401f805a083402b801f046e0ce410e401f8262007c01680570a5208ec19a852701ce09e43e8876d0fb2032c13282630446177c266880d117a23242cf849681cf188c313804504da017c3e8876d0196366c14f81b10376383c33e8083087e22f440e805985663c0200fc02d041a14a4287805901ce0adc07a84470886108400f40e780ae00b4106833501ce08d43e640e78682064402c802d04f204c419a851b0a4e083402b85290476039c040834f00fe39b4157812d083e193414c840081cf00b411d819100b209e4098820d00ae14a47138d9704d2039c30e84e30f0509a6134828708d619320c8c335005a083402b8191054f08dc10ec32d09fd064619a8059005a09e4098820d0a5208ec0c88081069e01fc09682af18fa0f844d9863c832300b411d8057066a016413c820d0a52143c10e801f0a1e0ca41ae8191087e22f210ec269073e096410e81bf1aba31f41fd82a704561e92157c1df055e280c06d87e70b790abe07c85b3145a0492134c5f7043a020c00a826880b300b41068057008a09cc09882af05be0cd402c83d3083a052c271859285bf011404182df088e110c21042df87a614f2157c273026209b40168045041a015c29482df069e01fc061833500be0164157843f02920f2c6cd83fb019604ac57a42df805a011402b85290106017419a83631e021f643e888c9101a17242cf85ae82cb2c5465e8b6a81eb095412c823708c10226338836280af00b402b808911d60d6c07a81651dd638ca0b2c02d00ae02241a984d91ae614a407a88eb1e4e030c3a4835b1dd6188c707842f08960f4c1d48527080601c40b281f104d618742f082dd81961e8a0b2c5010c46189c2cb82791d760a940b240f5811200b402b88eb0a9613646b9850100c6100c294850f001e389c76c8083008a03d425d8ebb0b1609d471983d11b26110c14287f1039b2e842a4817b1ad20ecc58d417b95ae35a456f40f5805a018c02b8ed91c4e003c04488eb0a9613646b986230c4e18742cb80e784d6137a044c02d00ae018c294808901ea039c71984170efe2bfc18340f5805a015c1068089069e020429480e707c60fb41fa80c301ea0e1476581931c1e3a5406d85bd0e16364c142826315f205ec0e68cbd0ea5073657c87d90a3a05ee5898b5316e2192456140f5818600b407383f30842193419a855904ba0f4c24584371c42312415887b30475039e20f8aff1b6d022607380890a4e00b403180571db2389c29482751b2e1c5c20b846b0f0d039e02b842107a2022602b802d00c6020c022878307da0cd429480890e56105c201850f08861fc2044c403084219341d48329088e022445e87788113101c007850f05fe1a8430e81c30cae264c15282b10ba60222055ccbd163102263f980ab0f620dbc31b4057811200b402b80e706a6140431385290102149c02f83fd01ea16241e486ff1d7503d60448501005a14a402b84d911d6152c29380e70c4e0d4c040805f07fa39dc06182dd047102260168057066a02042948063011212ec02f851b04ea04c40bd85ad093e137407a81cc82f716d43bf8d610b0a0ff41844089805a083402b834f0102018c29483350a4e146c061855905ba022421f83e10c9a122c19484371c423a546db868d0736312426685bd02f5022606185591c1e017c1cb81df1d6e10cc5018ecb0112186c06d8e950f5e165411c41cd8652073216ec08100be030c031826d04e604c411d8059055e10fc0a4864d014607341e58816855f383c7508d930b9a0a7c30c8eb70895094e7508ec50f5d057601586710da5015e016820d00c614a47138ed9010600540228057097609d411d821502ba364c14282530752111c03487a30f9e208c1578187063d094e2da877f1ac216142f08f21061105760318bd3177233f40df8ea909ba1dfc07ac3c907f9015e2878057003e0ea43c48463061603d44b9896303fe10aa00fcc5d0f1201a44d9844311de26fc35487d9137a257c4c8815d0b92007a02bcbb919fa3b4402b40f596ea2de458980f515bd08e662e87c1006e1f6403484cb0b920b7202bc057043a08d476441918ab60c2c3e040e789b235c2044c45d060901a656b8cbd15bd015e641825300da120c073402d832207640c8844300d212d4287802d047208d410784f109aa09cc135827500ae2b7c5a48ac316262a5c59c8b6b16a6022416b811702cd) (ReplayFast.packedGroup 6 0x2dda012c0e7020600940858ce51d56083c139826d01be0b8c05e40dd8c36297205ec10b01823aac27280bd080e1e4c40240bd8262042c06080b71ce6077c22081070f2a03740a480bc81bf037c1a785690a89040e073838706ce0e1408182af0bf60502081c02504e6042207dc9c71355039e07d810b06f6040c109806d06620e1408e80e701de0682081c0fb02160e141b3802504e6055207dc0fb0206009208ec0ef084226cc1014103842607f4136827319ca03040618453044103ee060802501de0dec07d81030666047473f821301ce0ea4036825682831e4c0b0410f828205140cb4025804a02d61a08e66804b02d4012810b02130e144c6879306ce0582012c025016a04244c6820f01de043c19e84610f26093a087c0c1131a100c210844507120e02084c98d0882030421f80bd9d021e3a05ac0b5004a0e1c2fd80bd02160e1405a8793017a042c1c280b5054a087a074c2850ea632f45a9876516f102f605e80e908822812074c025017a083c19e89c901de118412740bd816a009410783370212043c2018e73018202f405b83870c2a26cc09586c50dfa10dc27884b907c2279c1c6802b0322197407482d0821f030415d828504d60a9410784e5070e03bc30a833d08c2093c7398ce5018202f405b83870842107c36a83a9077e0f8c01580e90e9e028463584da8213009419b8ce5018202d41c38c3b0212100c75b86190c020a8a084c0b5018210fc3c740b5870e3aac15782b9004a076415b82b104d60e1c2e586151d560dec1b380c319a60a9410784e5047e08541978461016a36ac00d8bbd040e03bc1278407070e108472884370b6e042475e8e470ba21d743aa87290d763a0c48940b588c2030c027823f042a0764755836719a6389405a810f02ca081e3628c8b0f690596077824e821f0d3c31180df080e0d9c1c38403083e1b540158251063a10bc08487b5191a239c3b989688213042464689a712fa1b0c48a4109934227ac4c589e90bb2324a083c1df01c20dfc087409582ca253a012c107021602540848024840701b43b741a18752095a084c441088a10ec19e8595084231f44d98506812b00941358107012a03040844095820e042c08380951d561e5a04ac107004a02540d082031d5626cc3074203820e009413580950342080c755879284070ea40778b25176e2aa45da8cbd096237545d98203067e2faa0d0ceab03e23adc21f84330c36165408580b7017a1ebc115878e833b0f3c1a14095820e009404a810b017a02dc1098eab04d606846bb841f07c603bc0ce41a1883e0f8c10981f101de081c015826319f601b40cec79709650256083810b017a084c739802503be30ec0ce8439012a097a084c1db02120682168c3871a2e1054476424f849e35a45a28dd51559093e5938b0b1c5a2a42111c4150cb9087e4a58c6b126d07ce48f8999139e0e744ee4025804a09e4152810701de084c08581fd1aee0d0410181ed044615540f941ed849e2e62012c21f04f2041c07787c70426042c6728e7318760824103833d016e02f4073802b0e1607b401285fd088a0fdc2108c5d04ad07ce0f98b20849f2c6454e8c2b16f9088e5518b8300aa0e7a0f6c10b03da30ec7148ce5070e03bc151864d049e097416985c307ee0e6c1f789b30edd087e0838eaa83a7167c3ec4107866a041a0b0c387043e0bcc4cf822303a605840e8893a82c30bcc4cf81d302c224ec36682d086a31d3432e42f38f3624fa083c337020d095e2d7830b10b632f46158b6a8443253c4958937195e2362101c3870d1507ce5528c2b170907b63118203191d041e1c2810706ce05561208eae820f0d9c08388e503be3abc08382130412081c690810711ca077c1c38ee70c9a08fc11080df04d6334c712821303da03bc12b876f13661ef4095820b02aa130417981f284af093c0f68421083e1b541a881f304ae0bcc0274107870a041a1f2c4031a121fba0b2c92b01b224da083c107054a0d9c3c98790820f084c712823f0562360c0b281df020e0a7406d859082cb084c6bb8a7919a603bc26583e5136604ac1d483e307f60f1c0b244cb94f203bc210841f07520f8c1e7816582ca16bc730830a87cb0f943b844bb865e0f82259ca9516ca2b743428b5c892f11a462e448b88d231f2239c79f1281054e4b688f102a6238a1fbc3f709ba16342e1419d99ca1e020cbc19d0f6e065a22bc0db1b550c2622b830888c7180c326446189662caa22ec91b191a243a22dc20b080111663088459179a12a45e544598942128c5e744538a4a31843cb423984d609d411c442b895e19521fac4b10ec50e7e5518bad1c3a2c7a19cc7571642128458f400389f2000a097c1bf025e19c214ccb1d16e60a6466a8bfa85c30b8458984a716e90cb61cf833917f61a4434986510ca60cb41e4cb8318062d0219cc339163d0e7e5b58b3918061bac39b8d9f16e90e5e3f68bfa86732c5419c8b0686b72de465e8b2286731ccc6cf432d89d2367c3fb431f82c21b32185c5a9152d0bfe17f8b78860b22cc45488af116e22d474c88a285ff2b7c5a98d6d16250afe45088ce855f0cc400f42a78a46007a14ccba7167e13246f1429587b6363a0a8c5ed02a10196384806485171f1c2dc42878a8e206210ec505043904860f8812084d30afc145425180221eb211dc7610cfd00660f78018846f)) (q (ReplayFast.packedGroup 6 0x35342e48a4086bf0f7c51640c7942a0abc1608a4513fa00e400380c710222902063ca2d009a001c0fe8629080609cc10982a919ce0aac0634331948e1e2c1918a3285830b0416ac21113e10b0651682af13fa001c31282c50c3e014c1398a2904ee292c258810914721fe419881470c12032a153c2a704810a3e47f828386d2282a124c0f50295063e1f68c5e8307190c3d040d595a203cc5cd408d877a12bc6bc4051895215f4018836f182a34042f585e90dae1b8436c867900a1021e1de803f05aa15f408b835f18a21c6c3dd85eb0bd21b5c36e81c7030604443988e191c3e35140a686870b761afc36086bd0d7206bc3978283010e13d40f340518936063c0e381111c3e05ac70c857d022e07ac1de803f05aa1abc06a828f09f2120402881ad098a0e92028c051011a193a06ac5bb0582053408b81eb007e0b5435f86c10d7a1ae43ac81af0e5e24cc71880d5098a154427a82490a7106b638c875f1c61045608a81ac822717b4254811286e315f41b7c42b1c110da60c38a2886bf12a42d38c7b18a10d3e0098d96867f0ea4395849708310cb66dd84831ae5000e256800286531a5c3988699007a15ec1d7825e86330abc38742d185b60b420b2c64b02c90bee0238cce816b0e1c05a42f58fba1172166c48f100d0a2639282cc84d30a2413442539e4a094a179c6f90f0908ee245823a85c70e1c05a8240840f331c10386c30e46143c10a85dd0b3a08fa170c57100da15ba0e1c0a714de25da04dc09b045904766128e128207071c0e481cb114902d6016811d016903ee2b98dfe80e30e1c73a4019870e39d410680fb010201fc06183671cda383c03881c308420bd425e8483047e38841ff86210c4e0d3c00c8102838701c407d8367078e01fc0618e6d079e070a07dc07f01860d9c736807101f6070c153823f1dde028c28583190841070e1fe83fb09ba0c1a07dc0c306ce0a9c3fa40a18f2e1db2038c38711da0284170838711da02840e880fb00e2070a170c67b0d9a1dec61a89d28387315465141c1887e0bd208fc4a70aaa047c226410981e61d8a054c38700da0cd4032861f0c5a15c2036c3410382100c08483d300da3bdc13982c508863a846cb8525012901b605481c102120f4c20e855f0ac613b42878387001e145c4c985d30386148c03641c3838204242218ef682130cec0848211009d042605483290abe15942b18387001e042435081c3037606fc34f86708213148429181c10806042421f82d388861e3a084c38703821594291833b08420dac084424b8dc6194402a834704960bea168c1eb1b210abe19e8a2c85570f5c02284bd084211044c6878e8553110c1eb842085470f5478442a19d6a12dc2c4857e853300b4120421d86ba08741af428d838e072c46b425f8af63772127c643057a16ec463843c816730cc34c86690d221b8c01c84f701160c4464f80b3084637320e0c33b0382093c21f825e849f07040958f00838307042b285630abe12d41c3800f0152146419482d30b7e093c1fc425f84563c0212bc5ab07f109466fa88b082e72c545838b1b02e62c3a0e0c5650ac606dc23a8a410382148c054840911be236a127c4d506e21cfc3054239801601cc64e422f971a12b46d84115891e12342208114809712fc1ea804a844312dc278413b870a108203ec57b023219d439886a502761694319807c829f13ac6cf8da71aae053c6c5421f808a339a10bc669184500166058004840f175c1558a74840712dc1e881a50a85078e098856a834b17fc2fc82a10519068601c8d651841065e01c803314f9064667e8bf482cb0df460241618336168a09ec57d022e04f208ec11d087e0b220aac9d3186e265a08ec34106760554221844104221e3c201811c82ab0cec3ea4103870e00b44c6834300fe0204736815504e60bd424281030842280c3a08456820726341588369056e0d0c17a8485047e085415280ef02c2115c50189b302060d145668ba9171a12745724103870e040a0b0c23f042a0e1c3a083611366040a0aac34305de06741e3823f042a0a9475683431c1e0e1c17a843f088e1114231870b056216f40158227102e078c09581038f6a0aa40814145870e007c4c6410987521de2074c4b7045d031e0418e4b04561074520406d8f2e23fc4a88217126d019615380c700ca01b419a814480db0cd4109806d01d20ca45f1406d86d61f42032c2a7018e1104109833500da0194074cd7706520d82032c32900c901b608483350fa2084c03688c9101a10fc4fc81a50b3e03a44de41098a42110c3cb821303fa0882063c2a7066a031c08481458fa205064a688b106de252a084c0c7041a0a9c2a785210f26025414c86b70f2d031e1538109018e1104219852b01ea04740a083a913f210741d38e4b1a0e1caa0a0c43f1289047622187970eda09cc11c40e993520db445f4095812a2362063c4410c4e186c19a82a7021214ac76385c3018e0fcc7108475065234ca063c109054e3b1c29585c307c60cd422180f5018e0fbc20b89f90f2e1db4139826b05761cac07440c78c4e186c063843f0866102a084c20d1c4e0a9c19a800f0a9e124c37d864b086a0974686853f14e60b84083832d07c6110428f84430f2e1db413582750546178c2ed81b1087e0dd2083c05d01d9040e3da8c8d17b5039e77a891e81bf0ea474040bd9b2a) (q (ReplayFast.packedGroup 6 0x15fc3c6825f017213fc04c82651d71059e38e823f128a253c0e9895080ef059c0b78bf1042213bc2a7833d079e0cbc19186b100222ef403b8219046a03cc5c48325163108d656383251571086654d84f714fa11345444077842229e42a78077046a13dc10c8a8d089a2a0211ac211153508662c78a7b0aba2a3a03bc21114f2153c03b8b15158a2dec256873c80ef015403b8e1d162d01de27b80771592113458c416f97e20844277806d0a9e05bc19e83cf065e0c8c3588a7900222ef45528b8504322e6a0b7c33d02dd086603b8b9082df0cbc06a8aa482cf01b40b283cf084102961e988091cfd024e1bc8f2c804f0c8c5c440038a8615d425b8d611b8e01b41c38541041e024c108827504ee108420e83e3014a054c0d5800316422c6c56b8b13004e3102001c1671ad2000c54b41679ad22dc2001c2db1ad22ddc5a98b39095a046c0018d6702ce2d2414280851d71054e5888b5b15ba19045b040a58a86161c4fd84b71b8e08d415182410886385c182821908c9024e107853f0a8616142ba84b71ac2371c11a806d09da39f4052822b0a762ea45c08b9f167e2c745ab8b97147e12b4267811b042209d45508b630066191c31581670f16000c6b38153039e03cc078816f01260c22198ceb50b96277c101430f8dda1b9c34d86f3061d0b1618a85f0831b033c1624051831a0142043c18d010d093e0c6824e84d306341344329831a306218cc18d0e850c360c6866c8613063434442d5831a1962168c18d0cc50b360c68616858f063434741ab83561dac58941ab808200f456f41a78baa2b92086c10b021a038400c407180e20daa0c6c18d084d063e1e1818e831b0cdc0c68433031a0b440d5418d88a2113c4e58f19058e10dc22789bb03560cd418e844f031a04d447a418d831a069c4ff8a0f142212ac78f418d84ee06320d5c1a71ad2106a0d3c1a708aa11440d58377086626b20d5cf19089e063416681ab141a27fc48d8187149e181c4eb8455135e069c18e8a55066a0de41868a5f13a61bdc2888a190d361fa2168c45508a20ddc4d642cd865e069e4ff81a708490b1e228844f123610cc48c41a786460cec1f381a7081d06ae51783df031b109c0c6833713fd06360c68426834f069c20d418d949a0b340c681ab09520b1c18e8a3483570cbc51741a788aa06aa0c6c18d059a29340d3832f05a20c7452a42d188aa28640d5c9f51b5e1bda0d3c4a9076e0c74533418d831a0b3418e8a4d095211545fb8a34831b2934166832f063a11a42f68a2f077a06346b48a1a831b11540d581a7089e022c4fa86f70cd633440c685dd0d96332c4ca42cd94920cec166833508490b363828a4d095e3c7c78b42c7861a1bbc70841e3856e078a162c1d519210ae677382b9066e1532160c21100490826256851481c70824071427f9b0200cc3894007800e09fa0b0c00702c1069600381a48407001c1014257800e095a012c007004901960038064821f001c08742bf800e0c220bec00702f90abe0038814853b001c405428f800e0b32035c00700d5049600381248517001c3d54283800e1b1a0acc00702b108d60038234849b001c126425f800e0a72093c007024d0976003825c838b001c0e2421d87aa330a071c0e30515086647f81af8f3a11ca0b5c14d02d6115406881ae80af015c3094205800e04c418c80f901fe1fec26641fd86462e3a089c7310e76044a002c187000a119a0f4cd130ce6087208fc11f19aa30ca0e3c4ab0d4608620decdcf0d21026e003809a836f10fc4de41ad8af60ed408c8da282e32e642638b7c820712b42538bac81f735242438c62818f1bc46f8407d820622ac15f400780fa292c13a807d149628b40038d4f1482285407d8171148a129c0638a0b04de289c08b8a29036e104c6d681ac836f01f45258a2d142a031c505826f144e05c452284a7022e327414181ad867a27f2003c171000e07f4109417180fa292c0638a0b145a06b45208275042227c40af833d018e06f40db807d149628b46b18a0b04de289c08b8a15000e27f40b88283010a1e9c0b341ad80fa292c5168d990546004c13a817193fa031c51682c5036e06f41638d631b260a3a07dc0c7141601f45258a2d058a06dc0de80fb04ea28a46b189030dd216c46a189f102e23664151834e82e30b14520815f11a903ee0638a0b142a00f40038d75148901f650a80c7141600f4516800700fa291426480fb147a357c513857d06760cc207dca1500fa29140638a0b007a07e43488707055e290451680d38af604641da839107c60f3c20e407d855e28540638a0b096200f400384e50e3e1a4434b869d0e0e1cc40698a271abe28f42bd8119076a0ee412f83911aaa18cc03e80fb0409034e50a80c714161c7c34b87310d3219dc348870702221a7400382af042227c402984e5096200f44f681170afa38640f48a3d076a0ee416883931aa2304c12f8d550c6605c403e81c7035a034c33341e9800e0abc520821113e2014c50a80c714161c7c3488a2d097212c401e82c5058e0f0478486b113fa00443dc8d53146628c46c182d703d22892157ca15018e282c25882af148a1c7c34c83290cee28f46af8a27022e1abc16a42af942a031c50584b1007a07e434b83290e6228f46bd8d5f144d031e50a8a2d055e09b44fe8a2700720b04522835f149615f406383a907ae) (ReplayFast.packedGroup 6 0x132406983c1065a2df402d82fd0839034e00e8ae11632353c5ce871f0d221c1c0698b94803b00740a5819b1cda043a0a5c01d04ee2e740a58b6f043e2e540b4c3b10ef1052e20182a904e60aaa00ec0450106011400e816902960aa43e8416987520f5c3bc416783f21a5c3988d4502cb09ac5aa415d9592061c13a8b5e82af2dbc5ca83b30ef1054e26a802282932e6436f8b6f1c162a720a3cc151739049626680f90249050e02083a0827300fc01e8e3a825f12342428022823b016c0c4864481db0bec05a811d065e0bec05a82fb01b6064c04280ef042203b410d8b1f163200641a28317162e1ce460f411d810a03b417d82110c622b3c55c812f065e2b1c06d8c9b1592270c60f811d156904be06d819306360c5c00c8ac881db0bec077821116422b4408186e481c70eec0b440898e2a0b1a011c00309e1008619e80210482008c29180208047008419e829880430cec00182c1067a12e475984f1065e008401184d709aa134c108804d04b209540978279037e05f4128846b0921008e19e8003053200840268279002a004c4ef85cb045a008c026801505e23a041d381a708421104169402180063acc25c84f109ae0cf416085cb13be1354269832f0042003c04486b1087e22f43588777078e0fe40958b9680431ac4010801d028609e409c814701c603b40928447087e07820a3c02d0ac104e6191835c825f09640df83e481c7038c309814304c609e2094cd13046103ae021824081bb12b40d0400b9aaa1a6400580ea81af000c110409d807600d40208a7a813303cc2568c210ec61a64004821680db07540e788d680d70ef45ba404f800615b2024c5c9007a1c7c66b869708fa1cc46b5402980ba0d9200dc961031a2312001c09d0006006c036804904e60392001c049005201b432581650006004c1c1818b0e49000e04e801b000601b40354049813a006c001806d0092013c035c383087e110c2f982530455013e035801a8053006c3fc843f00d5006e04e8099009e26cc11580dd0006192c23a81b3088213bc276806d070e003c0b2818b05c2127c40b82f31bf200a400d8288809f0274001843f013213bc276806d0422013c072827501ae12ea072c2410f25035e04e8003087e01b427684ef013208440278437088e0d9c1c684450251013e21f812b0be603941a1804f01ae0e643c98c69047d039621f812b0be60bc41e380d7870e003c73e87af062e04ba04cc09d09de13b4001806d01ae03944d9822b01ba059432585f308ea309c170818b1cfa06c473b809881cb01b400184ed013a029c21f812b066e17cc222832b086e04bc22380e4825f39f41fe81bf1e5903961c686c503e6088c3a340d7866e035a06ec3831365035e036800309da13bc04e833d014e0e1c00785f301ae26cc11581650c96077423a8e7d05c206cc150857f07fe31741c78e21061611040bd815f0e8d035e036800309da13bc04e8139070e003c21f812b0656143424a839911be037412b409d813a000c0368ba90a9e2c7419e8acd089a13dc1918b8c813b000c7804093997a2dda035c06b0256000c780807787ba1fe2035c00309de01b41c3800f0a9e01ac5d48b1d098613cc27b84f904162e345a680a31e020f3402687ae80d701dc04e806b00362ef4072809280d7035c4d9809d09da01b4001807701ba0ff430d8c07060e007400884ef070e003c1058237086e051c1c381e1070e003c035817f044a1e4a06ec1b9036606fc049824c813b0e1c00780dd02ae26cc0a48003070e027403b84ef00da13b400780d71cfa095c11b82270f2504a61a886c481bb000c1fd80d7879626ca04ec07706f22f8a03bc32b041e01b403b81910f261fac11f4077800613bc2768387001e01dc634850b04ae0e644d9407780da08fc3c9406f82be0d62001c077042201b42a7800307a60f44037809d01ae118419b831d14f207dc34a873b16ee30745b640d7813a000c1e883a900ee01b4020846105c90276037846900da01dc00183d1077e0f4c1d481ab16262c8456b8b2316360bb436b87070a6e0f8c20f4097806626da037c06d00ee17cc00183bf00de025c04e853f02ca0d5420f409d87520e1c21f843706561de46dc823f06d5025e21f838717c60ea43bc8445080610dc223819d1186029c2b38c3713ae0e7448d406f80061114276806d00ee000c037821109de025c20f8447013903265b88cbd163502761c383bf02723914037853f180a12241f183d107a60ea4201800f03c2035c1ab819d013a200c06482bb050a03743a98cbd0ecd037614882650a1903263cb8152813b02740dd83870a7e04e4007815d025e0324133849f0a1a08cc11282dc81af1a840e2832b062a013c24f815d0252037204bc4ed00da01dc001806f0be60f441df83d30752100c1c38bbd088e10dc00e801b0022003c3bc81e106d60c0c14e828507c60d6c04b86b30ea6394c3b340978606093404b829c80df059471f400380ee13bc03684ed070e003c210864b02ca11a423682e10be604e42bf843308861104001816700de2ef418183ed049a0a3c06b8597012f0a5c149823c80df1084234864b042201dc276806d02ca11b417084330882000c0b380a7088613bc1c3800f02de06e40dd80970f1a03142fa820f00dd05be234864b02ca11b461384330882059c19580a708860e1c007864b05c2)))) (q (q (ReplayFast.packedGroup 6 0x2161d480e90076084408280fd010201fc06280b508b207bc0778c5d000e1e640c08085015d03a608080e915860ea40628081020203f408280fb15a6001c0ca83b707622b340868aca81d304043e740e596ee2c4c10d8ac2818b01fc0408101020a09d413b82e302f223fc06285b11d0204ec3f140c5803e09d408082e3070a03141b389b30f5103161e8827502ea040417183850f2e03945b140ab84ea04c405684b7025e008c26984d509a202ac281877f07f2031421f812a818b12dc011812f04ea04c426880ab0efe0ea40568139018a03a43cb87a4805b23fc1468e8111b2253c495802d00523a3a09cc275026212dc01184d1025e02ac1ed877e818b04bc13a84b7004603142688139087e1dfa09cc1310155031600180c5003e09d44c68066818b04e40a984b70046134426a84d304ea007c05682410e1a03140a3805882a709d4098801f0272090425b802309aa123c1bb832b0be104e625b802309a21354269812f04ea04c405680ab0a061dfc1fc83a907b61fbc3c440e98006112422380e88163007c7674009801202c2054c13915b1019600f823e805b3bc447f401f803e0cec1a080a8803f00b400f80b5066a0504002401f816a0cec220801f1d8e19941a08064829f018c15f414b8972054a0a4c0470399002e256815f001625520a3c32706660d72099c36306420d92092c413087e270208ec9d7082a30da08cc6a717f634e457b4015810600541c54117870a1e4a087cccb034610a2086c28307e235ba07dcab515a60ef4561406b975e01ac57340d7847a066411f407180e23aba020c03500822a22069c367021903362568c1a812f010404b40bf83560bfa055c4b70349027666582ad19b60e52044c0bf1599019e1c588bd0009016e139824080ab2db45c583b1172501361ad8069009a024c590404d809a32f438f8b6d037a2b0a026cab9162e2c4c4138c50805f02746d08a8b005e2aea015c31506c900a631f863b1279009e270802b0ce20c043908364802f07c407f80b7024900560318028800b01345cc87d1002e2b8400a8b97163200f42538005153a016c0af8b5f03f21a6432f86450002009c11c400580aa00145ce8d470fa1016e0028275173901560028b9d07b61f42026c015172e005c57087d104222a740af8005173a2c6425f820f167a191c5cd815316fa04745ca85890529001600280170b321fca002c01715c22c6400a8b970e3e1a6433b804d153a00143578b5f022e0592026cb19096200545cb801715c21c7c34b8731007a0eec1088b990b92059c23c805b16bd001600b8ae1163200545cb83bb02be0cf40028ac8804f061c013401780aa0cec00b804d16322e642538015172e019c5ce85c901122d546a287510d361a9a044c015172e005c5cc8067173a17245cd804d163209c45af85ed103607d2033c3df00ab1de4026c015009a09dc1f4404d802a2e5c0268b95075a019a026c04d0752005c5cc8015172e09dc7628b9d04e611242e48b5f0676249c5cd8ecf12b5005e00a8b9700aa2e5404483a90756005a044cb19197a01dc5b7406787be2e7202ac27700aa0cec00a83e90ef1015613b8b9d163200545cb8b9b00aa2dbc0208211153a3854370869b03f501561e587f8802f1fe45b74015802a033400b801504ee09b40694017802e00541df80fb0fa100761df8c63091e39146a98067055d00565708017077e2c6402a8323171200545ce85891b1e0cf45cd8ac902ba037200acb19003a2a740188017071a28dc258871f0d221a4c3288653002a2e64109834916fa02ac044827e802b005c1918b8916320efc0018f090676356c4ef8ac91736005459980b280ab2b8458c8b6f00aa2fec34c86df028e02b6001827502620cc202acae101ae2e743bc80ad00a9035e5b783bd0ef1022672c8d571b4e367c2bc85770b8e34a4297808881a72e745aa857d0155033658c8bf1002e0f14107841d167a0f8c1f68b7d072e2dba056c01d153a2e6458c80171b021a640c78015043a052202acb991632129c0f2801d153a2df402a82d70062005c1c68a371b0207b413f86910d321a4c0e7813302b6194432f86530c9e053c066808f01160c32055c01d153a2e6458c8d810d26194c34c865f0d221944253803303ca005c1c68a3716fa05c40f682d709d6369c6cf8481029e17142e3853309ee13ec18c405b8bda05da013c33d1591005e00b8027173a0f641ea805a804f005c0138b1901560f5c38f8ae08157005c1e9805b82ae2b82013c017079e1a6436f80170752007454e8b6f006a382200bcb95002e2e740138ae100b61a4438381ac80b7009c5708b19002e1c7c5ce4027803a2a7458c8027173236040138b99002e2e745ca801d153a1a6436f805b0e8a2dba02dc017173a0cec1398b9b16be17b419d833d084209042208950804f005c5ca8b9d17e205a45b74017802e2e5400e8a9d04ee2b841d9811916de016c19e826f17322b240ae8b55163236040f586cf0d221a6433480ad004d005e00b8ae107be1de202dc0d70efe11042104017972a02ac5b7805b1732366406b812f002e123c268820280b702ac5b78b19094e303419e815c803b016c3bc83a9083a2c6400e8ae1007a08445cc805b16de07e4348865107662e541068b3d07c60fb46018b7c80b700745708b191a9e2e7438f86910ca208445cc820d167a) (q (ReplayFast.packedGroup 6 0x2ba401f8c15176202b45d684a505d103be19e80c10eda35a401b40c196422c442f68b22801b061c33b8669001a04da046c94d12860db400b4051811a0142014c54f0051023601f808c8153007c2b04097890a025a043c4a9010d028602280f4812f1254077402b891604c411d40278142030401540258286025c054400f801e009a003c007004903ee003880081f3001c16f40f7800e0522052c00701490056003801480cf001c03340f5800e0922077c00f058903b60038cf281cf001c0a0407d800e01f2072c0071c9903860038d0681b7001c17d40d3801e095a068c007020d033600380f48197001c40640c9801e19c2061c00f0b05030600785de817b001c71b40bb800e389a05bc007117902d600388c8814f003c27040a3800e0e2a041c00701050286007849e813b001c45f409b800e232a00cc007114d005e00388b0801f003c003c3870032005c003809b013a110c050899b11f624840c186d10d0610fc21989c113a205b43ba8cde8143028405180a711fd028605180a11d01029e05180a111b206a449b40a3802e076404d40a1887e026a04ec4410137001c00b810b0136030c49b409b813630dc06187928137030c4a5402d866e0e0c2218335087e166413a82410059009e013831508b5020618e800480ff13dc36b86db0dc61cec1888c010846372a034c0030031013e01980f300120422012c8a7081a2302001c1170006253c01283871162075450086d10e52001446c8e410706252a00dc06913b9000e012801f009e0ae41b3801b0006029c1208ecf05620e0c29689d68007007c15c89dd004a0e1c46581d514021b44337804f06ce000c697813f1992259421a8069823a23ea00dc01f009e0e0c03480250c72007c0278367070e01fc05380811cde006c1b3874c810301a4040801f0572026c4c480ca8137007c001854f16ce2d9458884a11411021623d84c28103007c027836705720adc07382f480ff007c0278367004a090476782a51916246a034c0250c72007c027836705720af41c38181055a332c0e582470da219bc08d88c506f226bc06880f7014e090405a82b101f50096012807f121e0e1c45c80691336007c49b804f06ce0e0c1bc8995131e081c0e1872680ff262449b406983ae04342218994806f2ddc2f68b78804b007c15c8936803300644ed844111ee009407289bc803323dc01289bd01ca23dc2218019132d009622289db11ee265c2238019923a006401289cd02da02740db4025886600660e886390bce208c16786d10e5224744e9834d13b1005e00b8085003e3ab40408065041a01fc0128211000e026c7778261014600647658f2719fa0c4c05082b5089618341d483bf006e01a41ad8f01027601242d74019810a009400387250031028600b808505c6001c7368e0f003e3ab4032809b1dde028c38584cc8137021400b806505c6009400382b10136036c0768a030252006204dc017010a007c756820d05c6001c05d8e6d1c1e0094266870b078e1ac4242809f1b561d0400c40858186005a040c0170186005c035c01f0f91005e16480a10136020400b806b0109028605080168137005c060809b014310fc6a3409b8102005c042c275014102062208081002e16c47468a508103005c2d88d46802f005c19e8007010231147368017042203bc042848505de026c05b8e811e0902de0038081000a005c04282ef01a6110420182d2810b001c002808101a6070400b4081802e084407781df010202141e787931e09021604081df042203bc46d84211e0902061068007000a077c00c8cfd036a005c67080ed03d101ae003800503b6110c0694017802e001c002807f0102007c108838700d6383c1a180bd129a02140da80db01c2034c090842d0882110c139829f11fe06bc5f54085870e007c4a680071c1e001403f80810422280c64d8019062e0484139829b17d501ae05b8138802f007c1088339000e001410681ab0276033407f80f9002e02dc0fb806b0d2207bc1148111099a0a14093872b019232f40428b52819b084400f820d000e00140d5813b00d602f600f80070686001410682610ce61d6c67e8a03003101ae0d5833903ee02f403585ae817b03345bb80bd1979033634a873b0d321b7c2aa8c41019a2d2209dcb1f160e2c84589855513c504e6139820482630fac1d883bd15f901461de8050825711a4002411b8006007c732411786ce007c027410d83920754487410584ba0fcc0a74101970a370c5a140fd865e001207dc2cf0da2322c46289af12de25fc0b5891a81d31aec4b38687120d03160038512804b0014003c025070a0d9c00387a9088a236a038c01f1dcd00960388007865e001c0128275028901c64a8893700e223fc1c2836719961b443948cc7129501c61bd80c5070a01c2072c9d308220552062c00703c502d647d88d111ce091c47a40af96422ec45d6804915d1027e67e8daa8053190c014893e810b046c12240238972008a02ac6511c79001e080800700ca045c080801f000e08fc1c283670f5100ee3e286b0800f0cbc05a810101de0c74074800716da022c0724007816a03a4003803b018a084422c82eb0dc219ac18e80ef007632f46d48b16800f03a410880c5016a11641d48085000e07bc07e8105024e043404f84cc800f0ea418e80c5010203f4082872b00aa001c04581811b89) (ReplayFast.packedGroup 6 0xcf400f800500d60c8c2198015087e022401d8039018608ac0464015802a015c3138783079e00ec20040158efa36aa009c01f041a001c01a800f8176036c07b8097064e027a003c013066e0844106800f0176004c00a80190042090c00f8925019a090411f80a90562001a010c1190d221a746b48022800f00b421f837706ce046434887070ca2034475c8471000e10cc23783e3051600ac65e87db1e020f24024835a8033003c009801506ee007c50380631b6e38841208083091a1704158820108de045200ac0bb041a00fc67e80190042010c19080150c4e0162010c345003e01ac04f831518ba013200cc03f068a007c503806300d6020c0398020801f0844009801908d2003a011cb6b0cce2ce2007c01f041a108420f803f075213041a28cfd050e003c021806b0041003e01f80bb019a029c00780c90d6a009a010c04301d608fc1588d830099006605d8013041a007c5038353047e3b9c05081050a12027c04c4013803e0046108800b80d235a403a4007886611c40bf81588003002c2208007003e01dc1088001065e001400b8067126e110c21988ff12921e3408780f30bde2a22005c007014603f2003c0ab00420a9419e8065042a084403b8a7900e202a40588031003e04bc0a5802f041e12e4272806700220064045801307520f1c0b980d300aa001c197800b04b5004e00f84b9013a04bc011802f0d6208ac00986fd0e5a36aa018c2b1004100be00f8031067a0904158807101620a9411f82150806139400cc067011600bc00c88e30f7e239a045c0691332247c04d8982805f019c0458977121e25a43438c17005d022e16580d901d21b22018c0ad080600841528094805f16ec7188711069618cc045401d803a3bdc23480b2803b2fc405680f90172007400f8035066e0c74004834500622be40178b1716262ae478e89f4817311a407c801c8137175c380407b80b6029203ac00500b62dd2039c33f18b9019e47d801b80ce006c4eb812513b9019e033801b13ae01a44cd864302c610fc03d4067933601cc4e089dd00d2019c04d843d0d921b343ac86b90c86033c1618075039e006c4eb843113a225d42cd814d1bfe0d2c06382d5094605b409e407393ba01a40338531013610f436486810b021b343ac86b91a16190c06781cf10c225d42cd814d1bfe07fc12785a1018e09a427e849880cf026c4b2899b00e60d9c03380f106c20c4c4e8809b00d210f436482bd039e006c4eb80b905aa05b405e407380e6277203dc9c1026a02f2039c0691336006c4eb807b00e602f6221892080e701a4273809b133610f436687590d7219ec03980b908fe25d42dd859b0502347c6e0865b1be502e60a689748037266c22f801a816f007c00440b5830a17b41b782d10af215dc16640b3803e02be0578009000a01a42aa87ca815f007c004800500d20cf42aa8acf163e17bc0fe408d963a08bc56640038006023200ac00300290296001894c8147000c07340a1800604b204ec0031d11026600180bc8127000c05b4091800602d2045c003134901fe1048d6909ee2db2033c0030195016e2aa800880ab2a8454c8a8515262a9c0718a9e807f000c05140358006019a00ec00517e2007c056801d00b6015401f8b13151200d458680d70012310436b86e307a60cac58b80b9038e02446bf8243049601fc1a28b1508da03ec0b0405b803a066c0524055803a03b400f800917e202b4195803f15122c4c0608b17006a1da200ec01f000a2fc4056846100622ae45448b23162603cc39a86d70dc20d0c328866b07a630fc04e8b0d07622c6c091801d07461ab458a83e3068a0be201fc7d701f200fa018c0310012015413b87d717e22ebc08f80fc80ab065c00484ad14fa2b4c0fb86990dbe36f439a8ac2806300c4191803e80630154002803f17e20f4c004805b0aaa2b3c0188b8e80b7000c02d894c80ab0cbc01fcd69152e0f4c004803f158600c45b6831d001235a454b803f15862a5c025c099000900fe019800909520cac5b684f703ee1a5439d8bfd04e62d6a018c0b30bde04aa004c011164200c400483a907ae024a004cb2100122a9400880310fbe0aa4050403180122a945d4803116ee00fc06d8b84807f00245528ba900622ddc17b8b21065e0c8c19e800517222b441a38039011608341878100806300c45d88277002100c61db8cbd164100260088277176200fc5688b21006600c45d68d810fc21a64334804b17220c6c06a800907e9012e5908031175a360434c86690fc200fc568804b08ed00fe19e87e080631f8403b80118fc20006008803d164200fc5d68ae9154a00c40fc86990cbe000419e804b865e0352008c03d164200fc0818bad15d22a94018815f175207e419786910d321a4c00286510e0e197c381865313e62e140088bb1079e2ba40d68ba307da1072008c3d5043a012c210801101aa117c22083730efe0d14183403f95d202ac5d8871f0d22194407e814b041e03d201ecae9007e2ea41088bad0fc2036c5c2820d16422d0c01e80af00aa07e472c84050fd902be01f8ba9042209bc057405595d22c8401e820d168600fc5d48211175a1f8406d8b8516b207e472c8d5900aa1a4201fc21115d22eb4590803d1b0a0394197803e81cb2ba45908005007e036c0728d4f17621c7c348865100c203d65c28b431ba20c8c5c8403f96ee))) (q (ReplayFast.packedGroup 5 0x1c00e820f04221184011802f088a3462006c003003e3b9c19b80ae8007001c006806704ee007c001400d84e6001e00380ab001a001c0008211041e009400f846100520084013800f000a0024008800b077a0bac034802d05ce38b437085570aa609ac0e7815b01e219e405a8012801b0cdc00380ab000e003400f8001015200b2006c211000f00ac00f806900b60014003800f0056007c034805b000a00240108019004e0cdc00640158046009c0078003002a01041db8370805f009c0088079001500b60048027001e008400a80510021003601480650152003410a80870029000e00180c08057000c58f40298006284a013c0031625008e0018b1c8043000c56b401580062c3a009c003162100460018a88801f000c591400d80062ae2005cb07000702dc010800b003a003c001800d04ee31c465e400f804e003600680330c09003600683370042002c13982a704ee09cc010801f00220052006c033001a0cac00f800b04ee09cc01080ef00fd003601080050066255434c8669095a013c561400b8006008401289550d321b7c5118021001600ac0068337001a003c00980ab04f2083c0148003004200944aa86950e761a440028003004a12b40078b5316f228ac05f8b3904f609f40cf832b1baa01f45b6807f01e20b6427b8c1d0bd217ac0f38553011e0ca2009c02116ea00340018021004a2554349865300460cdc002400d80060084007802d04f202ac0068a951ad2000c5438a7f155e061c06e8aab023e0202006cd69002600b40018021004a255434c802902be2b0c0068b5a805b09d4009802d110e32f2016c00300422a5c009840304ea0084007802916a6317403740139ad2004a015c003004200944aa86990dbe12b439a4013800600840158013152d00ae0108b728027000c010802512aa00ac02584ad002500ae0108ac28053008456f40278006008454b40238aaa02144f7400f801e00860008019865e02ca00ac0a50052005c4958937129e2364036831f0879003e135801f04de09b400a800f0fca1cac4f08009000600946b4803700fd00561d4800e80271a5439d86910dc62b0c234831d018a2db2005ca970007000c005401181be003a005c2c90006002a007ccbd00122de40a887a28007000c0708443087e14f2005c00301c2018c02e80bb003a011400f89250a7a0ea4005803f04e6090419981330c4e0acc3c4400b8006038400f8061000a024c0078010800f0cdc0354003800e000c19782c9005a11a421f8e810f81000e003821100160014001832301ed002e00f800a800f001c1978013003e0834003800f008e017c05d80cd01b60844002803d0122) (q (ReplayFast.packedGroup 2 0x1914010827304da0052001c003000a008c00f8009014a00ac2a88003014a1e4c74089371256005c46c894f088210c41278d0500350016001801f00120074010800500f600ac00080ab0422009c0d5800f005a31041de826b0dba1b6c0898012800b001400184690591000e0038277001a00040018441003e) (ReplayFast.packedGroup 0 0x7c002802300060004055820f0422009c007800b0022385402986e10cc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20364 : (runProg 6 (evenMask 217) (s20364,get4 s20364 0) p20364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h82 h84 h88 h90 h92 h100 h102 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4330 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z937,Z6062,Z937,Z937⟩,Z2241,Z3218⟩,⟨⟨(R u84 Z179 84),Z4676,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1364 u28 28),Z6722,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2524 49),Z3452⟩,⟨⟨Z392,(R Z5084 u22 22),Z392,Z392⟩,⟨Z1809,Z7157,Z1809,Z1809⟩,(R u113 Z2727 113),Z3691⟩,⟨⟨Z671,(R (R Z5669 u36 36) u100 100),Z671,Z671⟩,⟨Z2066,(R (R Z7534 u24 24) u88 88),Z2066,Z2066⟩,(R u49 Z2927 49),Z3955⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4468 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R Z6227 u82 82),Z1053,Z1053⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),(R u127 Z3253 127)⟩,⟨⟨(R u65 Z238 65),(R Z4733 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1497,(R (R Z6801 u24 24) u88 88),Z1497,Z1497⟩,(R u49 Z2542 49),Z3506⟩,⟨⟨(R u65 Z440 65),(R (R Z5156 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u102 Z1954 102),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u102 Z2793 102),Z3758⟩,⟨⟨Z718,(R (R Z5748 u96 96) u124 124),Z718,Z718⟩,⟨Z2125,(R (R Z7554 u24 24) u88 88),Z2125,Z2125⟩,Z2979,Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4530 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z6382 u24 24) u88 88),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u110 (R u102 Z2388 102) 110),(R u63 Z3272 63)⟩,⟨⟨(R u102 Z288 102),(R (R Z4862 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6948 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2593 u82 82),Z3595⟩,⟨⟨(R u90 Z491 90),(R (R Z5372 u22 22) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z7317 u24 24) u88 88),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R u127 Z2841 127),Z3823⟩,⟨⟨(R u79 Z752 79),(R (R Z5773 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2164,Z7749,Z2164,Z2164⟩,(R u127 Z3061 127),(R Z4126 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4587 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1260 u26 26),Z6597,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R Z2475 u46 46),Z3359⟩,⟨⟨(R u79 Z335 79),(R (R Z4951 u22 22) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7088 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2636 113),Z3641⟩,⟨⟨(R Z588 u28 28),(R (R Z5469 u36 36) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2027,(R (R Z7516 u24 24) u88 88),Z2027,Z2027⟩,Z2891,Z3866⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5853,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2186,Z7822,Z2186,Z2186⟩,(R u127 Z3163 127),(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4430 u36 36) u91 91) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z950 84),Z6074,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2248,Z3225⟩,⟨⟨(R u1 Z200 1),Z4690,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1464,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1464,Z1464⟩,(R u113 Z2528 113),Z3462⟩,⟨⟨Z401,(R (R Z5128 u36 36) u100 100),Z401,Z401⟩,⟨(R Z1815 u100 100),(R Z7175 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2744 113),Z3701⟩,⟨⟨Z692,Z5694,Z692,Z692⟩,⟨Z2076,(R (R Z7539 u24 24) u88 88),Z2076,Z2076⟩,(R u113 Z2946 113),(R Z3998 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z6358 u24 24) u88 88),Z1070,Z1070⟩,(R Z2319 u46 46),(R u127 Z3259 127)⟩,⟨⟨Z249,(R Z4752 u22 22),Z249,Z249⟩,⟨Z1504,Z6834,Z1504,Z1504⟩,(R u49 Z2546 49),Z3525⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5341 u22 22) u91 91) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z7254 u82 82),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u102 Z2799 102),Z3762⟩,⟨⟨(R u15 Z731 15),(R (R Z5761 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2136,(R (R Z7559 u24 24) u88 88),Z2136,Z2136⟩,(R Z2991 u26 26),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4550 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z6395 u24 24) u88 88),Z1148,Z1148⟩,(R u110 (R u102 Z2394 102) 110),(R u127 Z3293 127)⟩,⟨⟨Z294,(R (R (R Z4866 u36 36) u100 100) u124 124),Z294,Z294⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6952 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u49 Z2598 49),Z3614⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1980,(R (R Z7401 u24 24) u88 88),Z1980,Z1980⟩,(R u127 Z2850 127),Z3831⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z2168 110),Z7762,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3085,Z4144⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4626,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1287 u91 91),Z6619,(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u110 Z2491 110),Z3378⟩,⟨⟨(R u79 Z344 79),(R (R Z5008 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7093 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R Z2670 u20 20) u36 36),Z3647⟩,⟨⟨Z618,(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),Z618,Z618⟩,⟨Z2038,(R (R Z7521 u24 24) u88 88),Z2038,Z2038⟩,Z2906,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5864 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2212,Z7852,Z2212,Z2212⟩,Z3182,(R (R Z4270 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4442 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z6163,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,Z2255,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z213 1),Z4700,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1478,(R Z6759 u82 82),Z1478,Z1478⟩,(R u113 Z2532 113),Z3488⟩,⟨⟨(R Z405 u88 88),(R Z5141 u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1896 u38 38),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2764,Z3718⟩,⟨⟨(R Z696 u46 46),(R (R (R Z5710 u36 36) u96 96) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2107,(R (R Z7544 u24 24) u88 88),Z2107,Z2107⟩,(R u113 Z2955 113),Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,(R (R Z6366 u24 24) u88 88),Z1075,Z1075⟩,(R u110 Z2375 110),Z3264⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4789 u22 22) u36 36) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1531 90),Z6876,(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u49 Z2550 49),Z3557⟩,⟨⟨Z459,(R (R (R Z5353 u22 22) u36 36) u100 100),Z459,Z459⟩,⟨(R u102 Z1962 102),(R Z7285 u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u63 Z2815 63),Z3774⟩,⟨⟨(R u79 Z742 79),(R (R Z5765 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2144,(R (R Z7566 u24 24) u88 88),Z2144,Z2144⟩,(R u90 Z3010 90),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4568 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,Z6534,Z1171,Z1171⟩,(R u63 (R u15 Z2417 15) 63),Z3318⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6957 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u113 Z2621 113),Z3618⟩,⟨⟨(R u15 Z529 15),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2002,(R (R Z7490 u24 24) u88 88),Z2002,Z2002⟩,Z2860,Z3849⟩,⟨⟨(R u15 Z764 15),(R (R Z5782 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 Z2174 110),Z7781,(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R Z3096 u28 28),Z4158⟩⟩,⟨⟨⟨Z141,Z4636,Z141,Z141⟩,⟨(R u90 Z1320 90),Z6669,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u110 Z2495 110),Z3399⟩,⟨⟨Z360,(R (R (R Z5015 u36 36) u76 76) u100 100),Z360,Z360⟩,⟨(R u102 Z1756 102),Z7130,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2694 u100 100) u124 124),Z3663⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5614 u36 36) u91 91) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z7525 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z2910 u88 88),Z3880⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2219,(R Z3200 u46 46),(R Z4286 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4454 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R Z6195 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2290 u76 76) u100 100),(R u127 Z3248 127)⟩,⟨⟨(R u65 Z226 65),Z4718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1491,(R (R Z6797 u24 24) u88 88),Z1491,Z1491⟩,(R u113 Z2536 113),Z3495⟩,⟨⟨(R u1 Z415 1),(R (R Z5152 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1923,(R (R (R Z7208 u24 24) u82 82) u88 88),Z1923,Z1923⟩,(R u102 Z2782 102),Z3735⟩,⟨⟨Z714,(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),Z714,Z714⟩,⟨Z2112,(R (R Z7549 u24 24) u88 88),Z2112,Z2112⟩,Z2965,Z4028⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z6374 u24 24) u88 88),Z1122,Z1122⟩,(R u110 Z2381 110),(R u63 Z3268 63)⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1544 90),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u113 Z2570 113),Z3575⟩,⟨⟨(R Z482 u26 26),(R (R Z5366 u22 22) u96 96),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u102 Z1966 102),(R (R Z7310 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2829,Z3810⟩,⟨⟨(R u79 Z747 79),(R (R Z5769 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2151,Z7736,Z2151,Z2151⟩,(R u63 Z3024 63),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4578 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1180 u88 88),Z6543,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3327⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7043 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2632 113),Z3633⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5414 u22 22),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z2019,(R (R Z7499 u24 24) u88 88),Z2019,Z2019⟩,(R Z2881 u24 24),Z3860⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2178,Z7790,Z2178,Z2178⟩,(R u63 Z3140 63),Z4170⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4654,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6713,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u49 Z2511 49),Z3420⟩,⟨⟨Z380,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z380,Z380⟩,⟨(R Z1787 u36 36),Z7136,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2707 49),Z3680⟩,⟨⟨(R u79 Z647 79),(R Z5656 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z2059 102),(R (R Z7530 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u49 Z2917 49),Z3886⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6002,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2236,(R u110 Z3209 110),(R Z4296 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4344,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z6063,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2242,(R u110 Z3219 110)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4680,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1366 u28 28),(R Z6731 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2525 113),Z3456⟩,⟨⟨Z394,(R (R Z5086 u22 22) u124 124),Z394,Z394⟩,⟨(R Z1812 u100 100),Z7158,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2733 113),Z3694⟩,⟨⟨Z676,(R (R (R Z5670 u36 36) u100 100) u124 124),Z676,Z676⟩,⟨(R u102 Z2070 102),(R (R Z7536 u24 24) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u49 Z2932 49),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4470 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1057,(R (R Z6238 u24 24) u88 88),Z1057,Z1057⟩,Z2295,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4735 u22 22) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1499,(R (R Z6803 u24 24) u88 88),Z1499,Z1499⟩,(R u49 Z2543 49),Z3517⟩,⟨⟨(R u65 Z441 65),Z5177,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u102 Z2795 102),Z3759⟩,⟨⟨(R u15 Z726 15),(R Z5749 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2131,(R (R Z7555 u24 24) u88 88),Z2131,Z2131⟩,(R Z2988 u26 26),Z4046⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4534 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z6384 u24 24) u88 88),Z1129,Z1129⟩,(R u110 (R u102 Z2389 102) 110),(R u63 Z3273 63)⟩,⟨⟨(R u102 Z289 102),(R (R Z4863 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6949 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2594,Z3596⟩,⟨⟨(R u90 Z495 90),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u102 Z1973 102),(R (R Z7318 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u127 Z2846 127),Z3826⟩,⟨⟨(R u79 Z754 79),(R (R Z5774 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2165,Z7753,Z2165,Z2165⟩,(R (R Z3068 u91 91) u124 124),(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4588 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1267 90),Z6603,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R Z2477 u46 46),Z3363⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z4981 u36 36) u76 76) u91 91) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7089 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2645,Z3642⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2028,(R (R Z7517 u24 24) u88 88),Z2028,Z2028⟩,Z2896,Z3868⟩,⟨⟨Z811,Z5857,Z811,Z811⟩,⟨Z2189,Z7826,Z2189,Z2189⟩,(R u127 Z3166 127),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4432 u36 36) u91 91) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),(R (R Z6114 u24 24) u88 88),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2249,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z201 1),Z4692,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1465,(R Z6754 u82 82),Z1465,Z1465⟩,(R u113 Z2529 113),Z3464⟩,⟨⟨(R Z402 u88 88),Z5131,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1892 u38 38),(R Z7183 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2745 113),Z3703⟩,⟨⟨(R Z693 u46 46),(R Z5703 u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z2081 u100 100),(R (R Z7540 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u113 Z2947 113),Z4002⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,(R (R Z6361 u24 24) u88 88),Z1071,Z1071⟩,(R u110 Z2326 110),(R u127 Z3260 127)⟩,⟨⟨Z258,(R Z4757 u96 96),Z258,Z258⟩,⟨Z1510,Z6840,Z1510,Z1510⟩,(R u49 Z2547 49),Z3536⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5342 u22 22) u36 36) u91 91) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7255 u82 82),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z2801,Z3763⟩,⟨⟨(R u15 Z734 15),(R (R Z5762 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2138,(R (R Z7560 u24 24) u88 88),Z2138,Z2138⟩,(R u90 Z2998 90),(R (R Z4072 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4558 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R (R Z6398 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u110 Z2397 110),(R u127 Z3298 127)⟩,⟨⟨Z300,(R (R Z4867 u36 36) u100 100),Z300,Z300⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6953 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u49 Z2608 49),Z3615⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5378 u22 22) u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1983,(R (R Z7404 u24 24) u88 88),Z1983,Z1983⟩,(R u127 Z2852 127),Z3832⟩,⟨⟨(R u15 Z761 15),(R (R Z5779 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 Z2169 110),Z7766,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3092,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4630,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z6647,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R u110 Z2492 110),Z3380⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1736 u36 36),(R (R Z7094 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2671 u20 20) u36 36),Z3649⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5610 u36 36) u91 91) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2039,(R (R Z7522 u24 24) u88 88),Z2039,Z2039⟩,(R Z2907 u88 88),Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5869 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2214,Z3188,(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4444 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R (R Z6177 u24 24) u82 82) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,Z2258,(R u63 Z3241 63)⟩,⟨⟨Z218,Z4706,Z218,Z218⟩,⟨Z1479,(R (R Z6765 u24 24) u88 88),Z1479,Z1479⟩,(R u113 Z2533 113),Z3489⟩,⟨⟨(R u1 Z408 1),(R Z5144 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 Z1899 102),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z2776 u22 22) u38 38),Z3721⟩,⟨⟨(R Z697 u46 46),(R (R (R Z5712 u36 36) u96 96) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2108,(R (R Z7545 u24 24) u88 88),Z2108,Z2108⟩,(R u113 Z2956 113),Z4022⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R (R Z6370 u24 24) u88 88),Z1110,Z1110⟩,(R u110 (R u102 Z2376 102) 110),(R u63 Z3265 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4792 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1533 90),(R Z6884 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u49 Z2551 49),Z3560⟩,⟨⟨Z463,(R (R Z5361 u22 22) u124 124),Z463,Z463⟩,⟨(R u102 Z1963 102),(R Z7291 u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u63 Z2820 63),Z3793⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2145,Z7692,Z2145,Z2145⟩,(R u90 Z3011 90),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4572 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),Z6538,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3320⟩,⟨⟨(R u15 Z314 15),(R Z4917 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1659,(R (R Z6958 u24 24) u88 88),Z1659,Z1659⟩,(R u113 Z2622 113),Z3619⟩,⟨⟨(R u15 Z531 15),(R Z5399 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2009,(R (R Z7491 u24 24) u88 88),Z2009,Z2009⟩,Z2862,Z3854⟩,⟨⟨(R u15 Z765 15),(R (R Z5783 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 Z2175 110),Z7782,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3124,Z4160⟩⟩,⟨⟨⟨Z146,Z4638,Z146,Z146⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6679,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,Z2497,Z3412⟩,⟨⟨Z366,(R (R (R Z5016 u36 36) u76 76) u100 100),Z366,Z366⟩,⟨Z1758,Z7131,Z1758,Z1758⟩,Z2700,Z3665⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5615 u36 36) u91 91) u100 100) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7526 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R Z2911 u88 88),Z3881⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5990,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,Z2223,(R Z3201 u46 46),(R Z4288 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4456 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R Z6203 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R (R Z2291 u76 76) u124 124),(R u127 Z3249 127)⟩,⟨⟨(R u65 Z232 65),Z4720,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1494,(R (R Z6798 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2537 113),Z3496⟩,⟨⟨(R u1 Z426 1),(R (R Z5153 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1951 102),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u102 Z2789 102),Z3739⟩,⟨⟨(R u110 Z715 110),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z2113,(R (R Z7550 u24 24) u88 88),Z2113,Z2113⟩,Z2966,Z4030⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z6375 u24 24) u88 88),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u110 (R u102 Z2382 102) 110),(R u63 Z3269 63)⟩,⟨⟨Z285,(R Z4858 u96 96),Z285,Z285⟩,⟨(R Z1550 u96 96),(R Z6907 u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u113 Z2572 113),Z3589⟩,⟨⟨(R Z483 u26 26),(R (R Z5369 u22 22) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z7311 u24 24) u88 88),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u127 Z2834 127),Z3813⟩,⟨⟨(R u79 Z748 79),(R (R Z5770 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2152,Z7740,Z2152,Z2152⟩,(R u63 Z3025 63),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z6547,Z1181,Z1181⟩,(R u127 (R u79 Z2446 79) 127),Z3328⟩,⟨⟨(R u79 Z328 79),(R (R Z4945 u22 22) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7082 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2633 113),Z3635⟩,⟨⟨Z567,(R (R Z5417 u22 22) u124 124),Z567,Z567⟩,⟨Z2022,(R (R Z7512 u24 24) u88 88),Z2022,Z2022⟩,(R Z2883 u24 24),Z3861⟩,⟨⟨(R u79 Z786 79),(R (R Z5787 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 Z2179 110),Z7798,(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R u127 Z3151 127),Z4174⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4660,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1355,(R Z6714 u82 82),Z1355,Z1355⟩,(R u49 Z2514 49),Z3434⟩,⟨⟨Z383,(R (R (R Z5020 u36 36) u76 76) u100 100),Z383,Z383⟩,⟨(R Z1788 u36 36),Z7144,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2717 49),Z3684⟩,⟨⟨(R u79 Z658 79),(R Z5659 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z2060 102),(R (R Z7531 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u49 Z2920 49),Z3902⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6022,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2237,Z3212,(R Z4298 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4422 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z6066,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2245,(R u110 Z3220 110)⟩,⟨⟨Z194,Z4682,Z194,Z194⟩,⟨Z1447,(R (R Z6734 u24 24) u88 88),Z1447,Z1447⟩,(R u113 Z2526 113),Z3458⟩,⟨⟨Z397,(R (R Z5092 u36 36) u100 100),Z397,Z397⟩,⟨(R Z1813 u100 100),Z7162,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2739 113),Z3696⟩,⟨⟨Z677,(R (R Z5671 u36 36) u100 100),Z677,Z677⟩,⟨(R u102 Z2071 102),(R (R Z7537 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u113 Z2940 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4474 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R (R Z6294 u24 24) u88 88),Z1058,Z1058⟩,Z2312,(R u127 Z3256 127)⟩,⟨⟨Z244,(R (R Z4740 u76 76) u96 96),Z244,Z244⟩,⟨Z1500,(R (R Z6804 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2544 49),Z3521⟩,⟨⟨(R u65 Z446 65),Z5179,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u102 Z1956 102),(R Z7243 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u102 Z2796 102),Z3760⟩,⟨⟨(R u15 Z727 15),(R Z5751 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2133,(R (R Z7556 u24 24) u88 88),Z2133,Z2133⟩,(R Z2989 u26 26),(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4538 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R (R Z6390 u24 24) u88 88),Z1141,Z1141⟩,(R u110 (R u102 Z2391 102) 110),(R u63 Z3274 63)⟩,⟨⟨(R u102 Z292 102),(R (R Z4864 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2595 49),Z3603⟩,⟨⟨(R u90 Z502 90),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1977,Z7357,Z1977,Z1977⟩,(R u127 Z2847 127),Z3829⟩,⟨⟨(R u79 Z757 79),(R (R Z5775 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2166,Z7754,Z2166,Z2166⟩,Z3073,(R Z4140 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4622,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),Z6607,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R Z2478 u46 46),Z3372⟩,⟨⟨(R u79 Z341 79),(R (R Z5000 u76 76) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7090 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2647,Z3644⟩,⟨⟨(R Z590 u28 28),(R (R Z5472 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2029,(R (R Z7519 u24 24) u88 88),Z2029,Z2029⟩,Z2897,Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5858 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2191,Z7836,Z2191,Z2191⟩,Z3175,(R (R Z4262 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4438 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6131,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2252,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z206 1),Z4696,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1470,(R Z6755 u82 82),Z1470,Z1470⟩,(R u113 Z2530 113),Z3465⟩,⟨⟨(R Z403 u88 88),(R Z5136 u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1893 u38 38),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2750,Z3704⟩,⟨⟨(R Z694 u46 46),(R Z5707 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2083,(R (R Z7541 u24 24) u88 88),Z2083,Z2083⟩,(R u113 Z2952 113),(R Z4006 u96 96)⟩⟩,⟨⟨⟨Z35,Z4490,Z35,Z35⟩,⟨Z1072,(R (R Z6362 u24 24) u88 88),Z1072,Z1072⟩,(R u110 Z2329 110),(R u127 Z3261 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4758 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1516,Z6843,Z1516,Z1516⟩,(R u49 Z2548 49),Z3542⟩,⟨⟨(R u65 Z452 65),(R (R Z5348 u22 22) u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1960 102),(R Z7256 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2806,Z3764⟩,⟨⟨(R u15 Z737 15),(R (R Z5763 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2139,(R (R Z7564 u24 24) u88 88),Z2139,Z2139⟩,(R u90 Z3001 90),(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4560 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R (R Z6399 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2401,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u15 Z302 15),(R (R Z4905 u22 22) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1629 u28 28),(R (R Z6954 u24 24) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u49 Z2609 49),Z3616⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1989,(R (R Z7406 u24 24) u88 88),Z1989,Z1989⟩,Z2855,Z3847⟩,⟨⟨(R u15 Z762 15),(R (R Z5780 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2171,Z7767,Z2171,Z2171⟩,(R Z3093 u28 28),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z6649,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u110 Z2493 110),Z3395⟩,⟨⟨Z349,(R (R (R Z5013 u36 36) u76 76) u100 100),Z349,Z349⟩,⟨(R Z1737 u38 38),Z7097,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u84 Z2680 84),Z3651⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5611 u36 36) u91 91) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2040,(R (R Z7523 u24 24) u88 88),Z2040,Z2040⟩,(R Z2908 u88 88),Z3878⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5899 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2217,Z3195,(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4450 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1023,Z1023⟩,Z2261,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z221 65),Z4708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1482,(R (R Z6795 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2534 113),Z3491⟩,⟨⟨(R u1 Z411 1),(R (R Z5146 u96 96) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u102 Z1900 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2778 u22 22) u38 38),Z3722⟩,⟨⟨(R u110 Z704 110),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z2109,(R (R Z7546 u24 24) u88 88),Z2109,Z2109⟩,(R u113 Z2958 113),Z4024⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R (R Z6371 u24 24) u88 88),Z1111,Z1111⟩,(R u110 Z2378 110),(R u63 Z3266 63)⟩,⟨⟨Z276,(R (R Z4797 u22 22) u124 124),Z276,Z276⟩,⟨Z1535,(R (R Z6887 u24 24) u88 88),Z1535,Z1535⟩,(R u113 Z2568 113),Z3561⟩,⟨⟨Z472,(R Z5362 u22 22),Z472,Z472⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z7292 u82 82),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,(R u63 Z2821 63),Z3794⟩,⟨⟨(R u79 Z744 79),(R (R Z5767 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2146,Z7713,Z2146,Z2146⟩,(R Z3012 u124 124),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4574 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),Z6539,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3324⟩,⟨⟨(R u15 Z315 15),(R (R Z4919 u76 76) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2623 113),Z3620⟩,⟨⟨(R u79 Z551 79),(R (R Z5401 u22 22) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2015,(R (R Z7494 u24 24) u88 88),Z2015,Z2015⟩,Z2871,Z3858⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2176,Z7786,Z2176,Z2176⟩,(R u63 Z3127 63),Z4162⟩⟩,⟨⟨⟨Z152,Z4648,Z152,Z152⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6683,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,Z2505,Z3417⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1762 u100 100),Z7132,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u49 Z2701 49),Z3668⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5616 u36 36) u91 91) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7528 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2912,Z3882⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5994,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,Z2224,(R Z3202 u46 46),(R Z4290 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4458 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z6207 u82 82),Z1051,Z1051⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),(R u127 Z3250 127)⟩,⟨⟨(R u65 Z233 65),Z4726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1495,(R (R Z6799 u24 24) u88 88),Z1495,Z1495⟩,(R u113 Z2538 113),Z3498⟩,⟨⟨(R u65 Z434 65),(R (R Z5154 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z2790,Z3741⟩,⟨⟨(R u110 Z716 110),(R Z5737 u96 96),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z2121,(R (R Z7551 u24 24) u88 88),Z2121,Z2121⟩,Z2971,Z4032⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z6378 u24 24) u88 88),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u110 (R u102 Z2383 102) 110),(R u63 Z3270 63)⟩,⟨⟨(R u102 Z286 102),(R (R Z4860 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6914 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2573 113),Z3591⟩,⟨⟨(R Z484 u26 26),(R (R Z5370 u22 22) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z7313 u24 24) u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u127 Z2837 127),Z3817⟩,⟨⟨(R u79 Z749 79),(R (R Z5771 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2156,Z7747,Z2156,Z2156⟩,(R u63 Z3037 63),(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,Z6559,Z1235,Z1235⟩,(R u127 (R u79 Z2447 79) 127),Z3352⟩,⟨⟨(R u79 Z331 79),(R (R Z4948 u22 22) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2634 113),Z3637⟩,⟨⟨Z578,(R (R (R Z5454 u36 36) u96 96) u100 100),Z578,Z578⟩,⟨Z2024,(R (R Z7513 u24 24) u88 88),Z2024,Z2024⟩,(R Z2884 u24 24),Z3863⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 Z2180 110),Z7802,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u127 Z3152 127),Z4178⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4662,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1356,(R (R Z6717 u24 24) u88 88),Z1356,Z1356⟩,(R u49 Z2515 49),Z3437⟩,⟨⟨Z386,(R Z5043 u76 76),Z386,Z386⟩,⟨(R Z1789 u36 36),Z7152,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2718 49),Z3686⟩,⟨⟨(R u79 Z660 79),(R (R Z5661 u96 96) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2064,(R (R Z7532 u24 24) u88 88),Z2064,Z2064⟩,(R u49 Z2921 49),(R Z3931 u96 96)⟩,⟨⟨Z917,(R (R Z6046 u24 24) u88 88),Z917,Z917⟩,Z2238,(R u110 Z3213 110),(R Z4302 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4426 u91 91) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z949 84),Z6070,(R u84 Z949 84),(R u84 Z949 84)⟩,Z2246,(R u110 Z3222 110)⟩,⟨⟨(R u1 Z195 1),Z4684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1452,Z6738,Z1452,Z1452⟩,(R u113 Z2527 113),Z3460⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5117 u36 36) u91 91) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1814 u100 100),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2743 113),Z3697⟩,⟨⟨Z688,Z5692,Z688,Z688⟩,⟨(R u102 Z2072 102),(R (R Z7538 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u113 Z2943 113),(R Z3986 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4476 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1059,(R (R Z6350 u24 24) u88 88),Z1059,Z1059⟩,(R Z2318 u46 46),(R u127 Z3257 127)⟩,⟨⟨Z247,(R (R (R Z4741 u36 36) u76 76) u100 100),Z247,Z247⟩,⟨Z1503,(R (R Z6805 u24 24) u88 88),Z1503,Z1503⟩,(R u49 Z2545 49),Z3524⟩,⟨⟨(R u65 Z447 65),(R Z5192 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u102 Z1957 102),(R Z7252 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u102 Z2798 102),Z3761⟩,⟨⟨(R u15 Z730 15),(R (R Z5752 u96 96) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2134,(R (R Z7558 u24 24) u88 88),Z2134,Z2134⟩,(R Z2990 u26 26),(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4542 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,(R (R Z6394 u24 24) u88 88),Z1142,Z1142⟩,(R u110 (R u102 Z2392 102) 110),(R u127 Z3292 127)⟩,⟨⟨(R u102 Z293 102),(R (R Z4865 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2597 49),Z3613⟩,⟨⟨(R u90 Z504 90),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1978,(R (R Z7400 u24 24) u88 88),Z1978,Z1978⟩,(R u127 Z2849 127),Z3830⟩,⟨⟨(R u15 Z759 15),(R (R Z5776 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z2167 110),Z7758,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3082,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4624,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1271 90),Z6611,(R u90 Z1271 90),(R u90 Z1271 90)⟩,Z2479,Z3375⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7092 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2658,Z3645⟩,⟨⟨(R Z591 u28 28),(R (R (R Z5588 u36 36) u91 91) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2030,(R (R Z7520 u24 24) u88 88),Z2030,Z2030⟩,Z2902,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2209,Z7846,Z2209,Z2209⟩,Z3177,(R Z4266 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4440 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z6139,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z2254,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z212 1),Z4698,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1471,(R Z6757 u82 82),Z1471,Z1471⟩,(R u113 Z2531 113),Z3467⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5138 u36 36) u96 96) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1894 u38 38),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2753,Z3716⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5709 u36 36) u96 96) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2084,(R (R Z7543 u24 24) u88 88),Z2084,Z2084⟩,(R u113 Z2953 113),(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R (R Z6363 u24 24) u88 88),Z1074,Z1074⟩,Z2347,(R u127 Z3263 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z4786 u22 22) u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6845,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u49 Z2549 49),Z3553⟩,⟨⟨Z455,(R (R Z5352 u22 22) u96 96),Z455,Z455⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z7273 u82 82),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u63 Z2814 63),Z3765⟩,⟨⟨(R u15 Z741 15),(R (R Z5764 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2140,(R (R Z7565 u24 24) u88 88),Z2140,Z2140⟩,(R u90 Z3009 90),(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4564 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1168,Z6495,Z1168,Z1168⟩,(R u63 (R u15 Z2411 15) 63),Z3317⟩,⟨⟨(R u15 Z308 15),(R (R Z4910 u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1630 u24 24),(R (R Z6956 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2610 49),Z3617⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5380 u22 22) u36 36) u100 100) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2001,Z7469,Z2001,Z2001⟩,Z2859,Z3848⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z2173 110),Z7768,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R Z3094 u28 28),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z4634,Z139,Z139⟩,⟨(R u92 (R u90 Z1318 90) 92),Z6667,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u110 Z2494 110),Z3397⟩,⟨⟨Z353,(R (R (R Z5014 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨(R u102 Z1755 102),Z7128,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u84 Z2686 84),Z3661⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5613 u36 36) u91 91) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2050,(R (R Z7524 u24 24) u88 88),Z2050,Z2050⟩,(R Z2909 u88 88),Z3879⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5954,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2218,(R Z3198 u46 46),(R Z4282 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4452 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1038,Z1038⟩,Z2269,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z225 65),Z4710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1490,(R (R Z6796 u24 24) u88 88),Z1490,Z1490⟩,(R u113 Z2535 113),Z3493⟩,⟨⟨(R u1 Z414 1),(R (R Z5150 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 Z1901 102),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2781,Z3733⟩,⟨⟨(R u110 Z710 110),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z2110,(R (R Z7547 u24 24) u88 88),Z2110,Z2110⟩,Z2961,Z4026⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4506 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R (R Z6373 u24 24) u88 88),Z1112,Z1112⟩,(R u110 (R u102 Z2379 102) 110),(R u63 Z3267 63)⟩,⟨⟨(R u102 Z277 102),(R Z4798 u22 22),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1543 90),Z6891,(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u113 Z2569 113),Z3572⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z5363 u22 22) u36 36) u96 96) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z7309 u24 24) u88 88),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u63 Z2826 63),Z3799⟩,⟨⟨(R u79 Z745 79),(R (R Z5768 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2150,Z7726,Z2150,Z2150⟩,Z3018,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4576 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1179 u88 88),Z6542,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3326⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4941 u22 22) u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2624 113),Z3632⟩,⟨⟨(R u79 Z556 79),(R (R Z5413 u22 22) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2016,(R (R Z7496 u24 24) u88 88),Z2016,Z2016⟩,Z2873,Z3859⟩,⟨⟨(R u15 Z767 15),(R (R Z5785 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2177,Z7789,Z2177,Z2177⟩,(R u63 Z3128 63),Z4166⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4650,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6685,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u49 Z2510 49),Z3418⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1765,Z7134,Z1765,Z1765⟩,(R u49 Z2706 49),Z3670⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z2058 102),(R (R Z7529 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u49 Z2914 49),Z3885⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5998,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z2229,(R Z3203 u46 46),(R Z4294 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4466 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1052,(R Z6223 u82 82),Z1052,Z1052⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z237 65),(R Z4730 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1496,(R (R Z6800 u24 24) u88 88),Z1496,Z1496⟩,(R u113 Z2540 113),Z3505⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u102 Z1953 102),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u102 Z2791 102),Z3756⟩,⟨⟨(R u110 Z717 110),(R Z5747 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z2122,(R (R Z7552 u24 24) u88 88),Z2122,Z2122⟩,Z2977,Z4034⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z6381 u24 24) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u110 (R u102 Z2385 102) 110),(R u63 Z3271 63)⟩,⟨⟨Z287,(R (R Z4861 u36 36) u100 100),Z287,Z287⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6915 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2575 113),Z3593⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5371 u22 22) u96 96) u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u102 Z1969 102),(R (R Z7315 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z2840 127),Z3820⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z2163 110),Z7748,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u127 Z3056 127),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4586 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u26 26),Z6563,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2454,Z3357⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7085 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2635 113),Z3639⟩,⟨⟨Z580,(R (R Z5466 u36 36) u100 100),Z580,Z580⟩,⟨Z2025,(R (R Z7515 u24 24) u88 88),Z2025,Z2025⟩,Z2886,Z3864⟩,⟨⟨(R u79 Z793 79),Z5839,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2182,Z7811,Z2182,Z2182⟩,(R u127 Z3154 127),(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4664,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1361,Z6721,Z1361,Z1361⟩,(R u49 Z2518 49),Z3451⟩,⟨⟨Z390,(R (R (R Z5078 u22 22) u36 36) u100 100),Z390,Z390⟩,⟨Z1808,Z7153,Z1808,Z1808⟩,(R u49 Z2719 49),Z3690⟩,⟨⟨Z669,(R (R Z5668 u36 36) u100 100),Z669,Z669⟩,⟨Z2065,(R (R Z7533 u24 24) u88 88),Z2065,Z2065⟩,(R u49 Z2926 49),Z3951⟩,⟨⟨Z935,(R (R Z6047 u24 24) u88 88),Z935,Z935⟩,Z2240,(R u110 Z3215 110),(R Z4310 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20364 ok20364)
