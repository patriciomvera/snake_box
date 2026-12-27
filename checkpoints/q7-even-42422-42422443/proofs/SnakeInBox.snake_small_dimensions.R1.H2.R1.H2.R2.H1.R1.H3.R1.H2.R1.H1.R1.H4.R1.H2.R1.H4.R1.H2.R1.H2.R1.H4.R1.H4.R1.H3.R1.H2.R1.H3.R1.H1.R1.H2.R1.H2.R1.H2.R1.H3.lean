import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 6936777505910978658346) (lf 90117)) (node (lf 15369412741) (lf 981870486714220572) (lf 15369412741) (lf 15369412741)) (node (lf 58829979639883) (lf 9298276008120105762874) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564993069) (lf 972892974609006674) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 9002902924058358759484) (lf 81000834017446539126980612)) (node (lf 16107700368) (lf 123159127375912) (lf 16107700368) (lf 16107700368)) (node (lf 62127843418129) (lf 1008926177123582030) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641320629) (lf 7969759126551875895304) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645553156100) (lf 1134986279256391696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 112155823800364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 972852292678778888) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 7969660049559096819724) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 783712100156768284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 1008918478797242420) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 1044957720505810986) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8560054943508725055508) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 73733) (lf 3260741) (lf 93465736773674) (lf 73733)) (node (lf 31338833174537) (lf 100059182366760) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1135012667535818816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1099000919121363032) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 3187075) (lf 972886377069412422) (lf 3154255887)) (node (lf 1089973376620322962) (lf 136354475212840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1089990970752647314) (lf 1117012562409111636) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 828737103596027912) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 7600869285471334072336) (lf 1761431) (lf 1761431)) (node (lf 12953526455) (lf 138546787287084) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 891789698409218060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 7305712370893166362636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730829) (lf 864776894657429532) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 9150548929844295155764) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1044957721445335096) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 97863783284786) (lf 11208302727)) (node (lf 128654538793098) (lf 918833285130780712) (lf 128654538793098) (lf 128654538793098)) (node (lf 7315628109) (lf 9150512914241415659596) (lf 7315628109) (lf 7315628109)) (node (lf 13577380161132323242064) (lf 6936606350433440595976) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389073414974177288) (lf 5637505059) (lf 1044950569250865232) (lf 10035389073414974177288)) (node (lf 12685058227) (lf 98961684070444) (lf 12685058227) (lf 12685058227)) (node (lf 102762974726248130400632852) (lf 9298239994716249522262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077785) (lf 7748524298456525225992) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139157) (lf 918813494458548240) (lf 14564139157) (lf 14564139157)) (node (lf 138001394393259) (lf 1008905284254859310) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 846758100181942292) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 891789697402585100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 778255) (lf 9150395794262824747036) (lf 778255) (lf 778255)) (node (lf 17248559265) (lf 918834385179476022) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 972858889278717972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 972878680488017976) (lf 5033517067)) (node (lf 16040452263) (lf 1080966172666970152) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929432590) (lf 1080987069562355788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 666607517010395144) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 6641530507245635469328) (lf 8560280160873489334360) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 927843783054671916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 105015709261880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 8560262102494514708488) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1116971880478834704) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 1008906384169156660) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8560280119092047478796) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 7896071240443822080028) (lf 2214830097) (lf 2214830097)) (node (lf 663623) (lf 864793388674187322) (lf 663623) (lf 663623)) (node (lf 1117024664621465828) (lf 1044957722653294666) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391789) (lf 1044916484659019796) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 828755795293700138) (lf 1106053)) (node (lf 15302295684) (lf 1134992876326518812) (lf 15302295684) (lf 15302295684)) (node (lf 12175328513094859710474) (lf 9150503900445091135552) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68726792233005) (lf 1044950569250971730) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 3178869) (lf 103361341423676) (lf 112710479093899)) (node (lf 92487031319405306755432466) (lf 131948912214056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026216531) (lf 1117015866715603022) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 6789203534629336137736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312389) (lf 918813493921415184) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 1135019264605519916) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 1044957718224109576) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 6272640659568023879692) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 918820090991149084) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 927840484922605620) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 122607492530226) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 7748434233061047418900) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1044928579286925354) (lf 9463472261)) (node (lf 1333122668064743462) (lf 113254932512808) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59928820162635) (lf 9150548936441364922432) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194319) (lf 122610311331932) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3416479) (lf 8560262136579375169606) (lf 9731956871)) (node (lf 33538661834773) (lf 1135043453861691432) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241820755) (lf 138553498501204) (lf 6241820755) (lf 6241820755)) (node (lf 16712130743) (lf 8560117987306438590472) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 1008905282241593360) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 1117010363385823276) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398294557) (lf 1004418175020449804) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 7305739392490930634764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615939724) (lf 963856087935975452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 1080987067951743028) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 122608163618876) (lf 958565) (lf 958565)) (node (lf 3375377) (lf 846758101054357524) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 8117540267814424346674) (lf 11208417415)) (node (lf 59927477723179) (lf 1116991671687872552) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 123158993207372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248952553) (lf 7748263089678137262088) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 1116999922052169780) (lf 118754504278096) (lf 9731956877)) (node (lf 16443154611) (lf 1116991671687872556) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215151174) (lf 1135030266030424154) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 9002902895471056437256) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139145) (lf 8855355968876922372112) (lf 14564139145) (lf 14564139145)) (node (lf 138001260044443) (lf 9150449847353957941294) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 81370236452884) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 7969903243938975268876) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 819740899725983772) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 7896134305132256542774) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1098959680724140052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624254603) (lf 3260771) (lf 8117513249515194957880) (lf 13624254603)) (node (lf 131403384971407) (lf 123158187737128) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 9298276018015710412876) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8559955857719852957704) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1008892088101863440) (lf 1044956067077619804) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1116994970222805036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 120959097626716) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 9003001974662858768392) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111123) (lf 8855401004873196158992) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 1008908583192444980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 860290894061338662) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 9003056020057410568204) (lf 2056415) (lf 2056415))) (node (node (lf 10805813393) (lf 7600977378459460927516) (lf 10805813393) (lf 10805813393)) (node (lf 5436399625) (lf 918836584202731578) (lf 5436399625) (lf 5436399625)) (node (lf 136355549880548) (lf 115455096930384) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457327) (lf 801731998506172454) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 846770193803214890) (lf 1138823)) (node (lf 100617059360903) (lf 9298122869240100470812) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 1008919579114192960) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824868412175078228012) (lf 1098993765584724050) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112710479093893) (lf 3252619) (lf 972880880853516348) (lf 112710479093893)) (node (lf 102816485367955) (lf 123159664312360) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668838203410) (lf 9298276019115222040654) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1135043461982863540) (lf 7748434226463977652232) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 810733704834072708) (lf 123154966347792) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136297) (lf 1080977167783411756) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1098953083654496264) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 8560036924712169029644) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 123155771621404) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 963869282075836468) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990887) (lf 97863783407666) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 801722104780570644) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1155205) (lf 3244363) (lf 846774593728774194) (lf 1155205)) (node (lf 32438747504683) (lf 15032746024) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625469003) (lf 1117015865776078912) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 1099005867393450088) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3539325) (lf 9003056051943247773766) (lf 13892706443)) (node (lf 64325255864341) (lf 927837185984806956) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1008926177660452950) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 846751502105542664) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 7527091316375616405520) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 1117012562409111596) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 1044957718492545036) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067049149) (lf 8560117989505461846028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 1116978477548273692) (lf 270359) (lf 270359)) (node (lf 11806492703664705601592) (lf 9298239976024551850036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1044957721713770556) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 891794097328144404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3359067) (lf 846777890384609336) (lf 1122313)) (node (lf 1351139265865949196) (lf 100061195714600) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 13758972044) (lf 8043744298613848326220) (lf 13758972044) (lf 13758972044)) (node (lf 7852679219) (lf 630578721870413832) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 1135019264605519907) (lf 127550597431376) (lf 10805715085)) (node (lf 134702859493557) (lf 927841584031383596) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415315) (lf 1135039062526099568) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 945830694042075144) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878684649324680) (lf 7896134284241535614992) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150619963546) (lf 981880382318870574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053652125) (lf 1004421474092253204) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007711) (lf 972854491232206860) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 7527109337371195686940) (lf 1269903) (lf 1269903)) (node (lf 5839118407) (lf 1135007169977679926) (lf 5839118407) (lf 5839118407)) (node (lf 66527500754985) (lf 1098987168514957382) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408169) (lf 9002956945263654748180) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13624369291) (lf 3244397) (lf 8560262128882793775160) (lf 13624369291)) (node (lf 16174817455) (lf 927853678659469352) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998018190) (lf 1080977167783460942) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 747672310303211528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 783705503087001616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 105558753935404) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 860278797419986952) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 6124985642184786214924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 8855419019271705673744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 7600923348458071916596) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890961569) (lf 1044940128051331110) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023615) (lf 7748380189865518874644) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 8855355975473992138780) (lf 1581217) (lf 1581217)) (node (lf 663561) (lf 123157785247802) (lf 663561) (lf 663561)) (node (lf 7449960523) (lf 120952655151184) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 828753598149492774) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 873778601320824964) (lf 3522881) (lf 891806190077001770) (lf 873778601320824964)) (node (lf 126456052433063) (lf 1135030261869674524) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478226456770) (lf 981890277923520576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 1044957723592818776) (lf 7584211047) (lf 7584211047))) (node (node (lf 918820095555379338) (lf 3449251) (lf 9003056046445689634876) (lf 918820095555379338)) (node (lf 837769598330101906) (lf 123159932780584) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133605092909203) (lf 1117010363385823316) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 9002812823478508863496) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 7527055287578597376016) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 119852807913516) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1004393985764278284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7969759128750899150860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 783712100156801052) (lf 121506840682637) (lf 121506840682637)) (node (lf 1135011022429913244) (lf 1116991671688134708) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 122607895183416) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 7969822183543728963604) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 891810590002561074) (lf 4764803079)) (node (lf 102816082649227) (lf 95663149137960) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315529805) (lf 927853679062138956) (lf 7315529805) (lf 7315529805)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 972888577434910794) (lf 7600842263877932630150)) (node (lf 103916265447603) (lf 1116988373152940076) (lf 103916265447603) (lf 103916265447603)) (node (lf 7852499029) (lf 1080987070233444438) (lf 7852499029) (lf 7852499029)) (node (lf 66528440393833) (lf 8560136001704948105224) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805747849) (lf 864770298930003984) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648939) (lf 1117024657037197356) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043788) (lf 860278798225293332) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139104664395965) (lf 8117414146134136815628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221199) (lf 7084360458003596869660) (lf 221199) (lf 221199)) (node (lf 12953559225) (lf 864791189650931766) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 1004413780866187334) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 8117477200926966628372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9731907717) (lf 3490139) (lf 8560181064089500958776) (lf 9731907717)) (node (lf 11745452199) (lf 1135007169977434152) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 9298122895628379537484) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 6789068426640514777096) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 123159665205334) (lf 9002984000946279481426) (lf 3422724115)) (node (lf 12685058197) (lf 1080963973643681836) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164807) (lf 122605479125012) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 1098953083654373384) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 963849490866536464) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 1135002771931168814) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 1044957719029415956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138689183988937637950) (lf 1098955282677628940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 9298122883533751631926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 1004418179181199434) (lf 8121032745) (lf 8121032745)) (node (lf 3522857) (lf 9002983966861419020308) (lf 3522857) (lf 3522857)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 9003056044246666379320) (lf 24740957921293)) (node (lf 16107700398) (lf 1080976068271767592) (lf 16107700398) (lf 16107700398)) (node (lf 5436465169) (lf 1008923978100293710) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389300) (lf 6789167505832317108232) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981046450943836164) (lf 79170474672144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 1080969471201902636) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 74773166686216) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302006923448) (lf 7305577262904345001996) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569877) (lf 1117015862554853392) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 1008911881727377460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714764448) (lf 122606687453222) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 6936741465019331723284) (lf 2105473) (lf 2105473))) (node (node (lf 15101075617) (lf 7896134290838605381660) (lf 15101075617) (lf 15101075617)) (node (lf 7047159889) (lf 1008923976758116410) (lf 7047159889) (lf 7047159889)) (node (lf 16846250187) (lf 7248535632) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 91266713518118) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8560090984400371990570) (lf 155653)) (node (lf 1474692) (lf 123155771981852) (lf 1474692) (lf 1474692)) (node (lf 50033081278475) (lf 918839882737614912) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930637) (lf 1004421478253002834) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 972880879511273532) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 1135020364117164072) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 9150566958536455831630) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 8560054936911655288840) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 810727101253910544) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 123158993141804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 990866691188293640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 8559955859918876213260) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 819740897712603164) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 8855355988668131672116) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 846774592856358962) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 7305712375291212873748) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1098971775352045610) (lf 1409392645)) (node (lf 57728185999399) (lf 102258474057768) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 8043744292016778559552) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1044956066809110620) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3219847) (lf 1044943972181082182) (lf 5301739535)) (node (lf 1482805) (lf 138553498501160) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 1135026961187029076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7748461248061741924360) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 810727103401459728) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 981902372551442476) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1004411577950584844) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8560090967907697573900) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 918820090991181852) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 1008926175378751540) (lf 516143) (lf 516143)) (node (lf 860261) (lf 122607895412792) (lf 860261) (lf 860261)) (node (lf 3244301) (lf 846758099175309332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 1098976173398556722) (lf 13355786375)) (node (lf 128655344099466) (lf 98961684070440) (lf 128655344099466) (lf 128655344099466)) (node (lf 6241755149) (lf 9298086866831360507980) (lf 6241755149) (lf 6241755149)) (node (lf 13577380161132323209296) (lf 7305541231908302716936) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 138546786959395) (lf 115455969345616) (lf 10035389081661512728588)) (node (lf 103915996995733) (lf 963869282075574316) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 9298276023513268551766) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 7969885227341442498568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458889) (lf 7896125277042280857616) (lf 12416458889) (lf 12416458889)) (node (lf 138001394393243) (lf 9150395804158429397038) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 891794096455729172) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 8560181039900245147660) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614215221262) (lf 9297969746852769595420) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 7896125297933001785398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 972886377539240006) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 990873288056635412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597722763) (lf 3514795) (lf 990893079265935416) (lf 9597722763)) (node (lf 16040452239) (lf 1135009369000722472) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717255) (lf 1117015866581385292) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 7748299118475156291592) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 9003002018643323879512) (lf 12013707411)) (node (lf 1499191) (lf 102260219002924) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 105015977697340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 972852293551194120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550643867) (lf 1134986279256752144) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 9150404814656219037748) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 860280998456541222) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 990868891083964428) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 1008911880116764700) (lf 4362346525) (lf 4362346525)) (node (lf 729159) (lf 1008911882130030650) (lf 729159) (lf 729159)) (node (lf 131957033582820) (lf 111057922941002) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522861) (lf 9003056024455457079316) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 7969822195638356869162) (lf 1138821)) (node (lf 15302295684) (lf 8043744272225569259548) (lf 15302295684) (lf 15302295684)) (node (lf 12175328519691929477130) (lf 9298077853035035983936) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 110016824881924623630630988) (lf 1044957723190165586) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321394720901) (lf 3228021) (lf 1098981670956695612) (lf 86321394720901)) (node (lf 102816619602099) (lf 136347495596072) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668972429395) (lf 1135030265225117774) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104664461493) (lf 6936777487219280986120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147990677) (lf 927820693310373904) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 113255335444524) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 74774039224328) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 6789149493632830849036) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 927827290380107804) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138589) (lf 1008919578308886580) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990885) (lf 1004418177570586674) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 7969795161945964691476) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 9003056036550084984874) (lf 10000343173)) (node (lf 1333122667058085896) (lf 5637505064) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6241755211) (lf 9298122889031309770816) (lf 6241755211) (lf 6241755211)) (node (lf 16175194287) (lf 127550597431391) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3441021) (lf 972886378411655238) (lf 11745239183)) (node (lf 64325524299827) (lf 810743593928343596) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 1117024657037197396) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 828737105475076104) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 8855247882485865283600) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 1135024762163740716) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 1004421473555382284) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 828739302619283468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414155484147122316) (lf 981870486713892892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 1117015864970772532) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 945859282216828988) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 9002857866071852417044) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 972875383295377458) (lf 13355901063)) (node (lf 59926403964941) (lf 1135006070465789992) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849485) (lf 1080976068271833164) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 7969624018563054534664) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956873) (lf 963877535526600768) (lf 1098997064119550032) (lf 9731956873)) (node (lf 134702322573461) (lf 1135006070465789996) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 909801896888844296) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 828750302433935496) (lf 9150503874056812068880) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 918829987132964910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218701) (lf 122605479264276) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056863) (lf 8117477196528920117260) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 7896026204447548293148) (lf 1564833) (lf 1564833)) (node (lf 696397) (lf 123157516812342) (lf 696397) (lf 696397)) (node (lf 9076870068535266164902) (lf 1044957722384859206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7969939277134040809492) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476787339) (lf 3309923) (lf 8560235107285029503032) (lf 11476787339)) (node (lf 131403384938639) (lf 1080969471201902632) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 666607518889443336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 9150287701274697891856) (lf 9003056064037875679324) (lf 12013756563)) (node (lf 101717107957927) (lf 1135009369000722476) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 127556167467103) (lf 5973401685) (lf 5973401685)) (node (lf 141303956185273) (lf 1044909887589253128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 9150548910053085855760) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 9150422829054728552500) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827031) (lf 1004413778718703654) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1098955282677858316) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 918820091528314908) (lf 12953329821) (lf 12953329821)) (node (lf 7047012361) (lf 1008918479199895610) (lf 7047012361) (lf 7047012361)) (node (lf 1925227) (lf 122609640030288) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 8560090982201348735014) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 7969840210036866383914) (lf 1204359)) (node (lf 127005875364007) (lf 1008926173768138780) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 9150512907644345892928) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623227781164) (lf 1099000918718709842) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 702640716170477700) (lf 3375481) (lf 9002983988851651575868) (lf 702640716170477700)) (node (lf 133603213615283) (lf 1080981565829988392) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972421138) (lf 981902372551442516) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1117027414004498612) (lf 8117369107938839773192) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1080943082922672144) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 1117005965339246636) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 666609717040283660) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 747674511205515276) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 1080949679992406044) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787683484) (lf 981883680853753908) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892547) (lf 122607492759602) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 9002812830075578630164) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1220741) (lf 3490125) (lf 891810588123512882) (lf 1220741)) (node (lf 32438613270539) (lf 131948911886376) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458688525) (lf 1135030264285593664) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 134148204101727) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3359103) (lf 1098987168515063878) (lf 11745222791)) (node (lf 64325524299797) (lf 95663149137964) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241853525) (lf 8855419057754612645974) (lf 6241853525) (lf 6241853525)) (node (lf 16577650871) (lf 7748479262460251439112) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 819734302656217104) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 131956428636204) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 76973062479884) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719069) (lf 828739304498331660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 1134992876326191132) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 9298276004821570879540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 103361341546556) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 9002902902068126203924) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751602697) (lf 3391835) (lf 8560136028093227171896) (lf 2751602697)) (node (lf 1433647) (lf 123157516566568) (lf 1433647) (lf 1433647)) (node (lf 120960038027404) (lf 1008923977966075980) (lf 120960038027404) (lf 120960038027404)) (node (lf 7718199347) (lf 9002641686692668473352) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 123159128334414) (lf 1099005860212703312) (lf 10805715081)) (node (lf 12416622741) (lf 100061195714604) (lf 12416622741) (lf 12416622741)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 972852292208951304) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320429704) (lf 1008919575892967440) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227823600260169882) (lf 123156979941422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 990873288258060308) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 974959) (lf 990868890010124300) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 837755298235498524) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 8043744286519220420662) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 1099000917913403462) (lf 8121098345) (lf 8121098345)) (node (lf 3424553) (lf 8117540251321749930004) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624500363) (lf 3260781) (lf 972878681830260792) (lf 13624500363)) (node (lf 16174669969) (lf 112155823800360) (lf 16174669969) (lf 16174669969)) (node (lf 8781650092016033906830) (lf 1117005965339295822) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 7969741112153366380552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 810727101253877776) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 963875879145439276) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 846751503112175624) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360888) (lf 6272559594774731063308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 9150566924451595370512) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 864790090139303988) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474209) (lf 1044926379995160614) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958111) (lf 8560036929110215540756) (lf 1958111) (lf 1958111))) (node (node (lf 1843361) (lf 9150503880653881835548) (lf 1843361) (lf 1843361)) (node (lf 860249) (lf 1080966172667183162) (lf 860249) (lf 860249)) (node (lf 7181262891) (lf 122610311200848) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 846767996659007526) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 8560181056392919564330) (lf 1089541)) (node (lf 126455515504774) (lf 9298275991627431346204) (lf 126455515504774) (lf 126455515504774)) (node (lf 8043708269824413548682) (lf 123158187900992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 118754504335448) (lf 7584211023) (lf 7584211023))) (node (node (lf 918820095354028164) (lf 3473785) (lf 1098981670956924988) (lf 918820095354028164)) (node (lf 1089973376620331187) (lf 1080983764853276712) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970954113218) (lf 1135024762163740756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147495) (lf 6936804508817045258248) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 783705505637187600) (lf 1237139) (lf 1237139)) (node (lf 106115288719541) (lf 15033073708) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191345281055680184474) (lf 1004400582834143244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 8560054939110678544396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 810733698323677212) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898681500) (lf 1135006070466052148) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1089999768121016514) (lf 972878680957845560) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 945853783786258482) (lf 4765048839)) (node (lf 129205167055019) (lf 1135002771930857512) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448781) (lf 7896134317226884448332) (lf 5436448781) (lf 5436448781)) (node (lf 62129722695761) (lf 6272523563778688778248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 3506559) (lf 990902975944425546) (lf 1187857)) (node (lf 12416622771) (lf 819754091852234796) (lf 12416622771) (lf 12416622771)) (node (lf 6241820693) (lf 1117015867252473942) (lf 6241820693) (lf 6241820693)) (node (lf 66528440393785) (lf 846751503984590856) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14563942549) (lf 1008911879311458320) (lf 14563942549) (lf 14563942549)) (node (lf 103916399648923) (lf 1135039055815114796) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839352759550854397980) (lf 1004393986301149204) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153060609606975708) (lf 8560136003903971360780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 7527082315773431414812) (lf 778267) (lf 778267)) (node (lf 12953559201) (lf 1008911881861595190) (lf 12953559201) (lf 12953559201)) (node (lf 16577798375) (lf 108858027147334) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560199058696801173524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79174032212100) (lf 3539291) (lf 891813888537444408) (lf 79174032212100)) (node (lf 11745452175) (lf 864793387331960872) (lf 11745452175) (lf 11745452175)) (node (lf 44535523139655) (lf 1008926176989364300) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 6936642379230459625480) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 123159933640794) (lf 8560280157574954451026) (lf 5570207763)) (node (lf 16443220149) (lf 1116992771199516716) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 105013293342740) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 8117513223126915891208) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107144219) (lf 981863889644453904) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1008923975952810030) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763637916) (lf 81371108990996) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 9002956940865608237068) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 9297996768450533867548) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 1008926175512969270) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 1004421477716131914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 8560280123490093989908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 1098979471933669432) (lf 42333143965709)) (node (lf 16107552912) (lf 1117004865827602472) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 6936741458422261956616) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156114) (lf 123154966315024) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7010591510958326464662) (lf 1116998268757737516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007638) (lf 122604673957896) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854496202495295672) (lf 7453151215494289850380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569869) (lf 1135030261064368144) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 9150449850652492824628) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005191840) (lf 1098983323579875366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067577) (lf 7453250299084138692628) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 1008919576698273820) (lf 319523) (lf 319523)) (node (lf 12101532535098593296392) (lf 9298122885732774887482) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16846250155) (lf 14966161488) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 9002956955159259398182) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 801734199408476202) (lf 155659)) (node (lf 1867956) (lf 1080949679992766492) (lf 1867956) (lf 1867956)) (node (lf 12175328519692063703115) (lf 7896125303430559924288) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68727060930605) (lf 990907373118521426) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720907) (lf 3506545) (lf 990895278289190972) (lf 86321394720907)) (node (lf 32439284441139) (lf 119852807913512) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 9298140911126400680014) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 765686710691774472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925139) (lf 819734300642869264) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 1080976068271767596) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1004423672310235144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 666609717912698892) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 837755296490520604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399665309) (lf 9150503893848021368884) (lf 103916399665309) (lf 103916399665309)) (node (lf 13060808272824844976162) (lf 1004411580500721714) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8657969217) (lf 7453286327881157722132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3342661) (lf 8560262121186212380714) (lf 106501)) (node (lf 57727112241161) (lf 105557411594280) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448843) (lf 1008923977160769600) (lf 5436448843) (lf 5436448843)) (node (lf 16175194347) (lf 1044957723861254236) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3375485) (lf 108858899562566) (lf 5301985295)) (node (lf 31339638579221) (lf 1117024657037197352) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385299) (lf 131956428636244) (lf 5973385299) (lf 5973385299)) (node (lf 16712130791) (lf 7969822176946659196936) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 7896017190651223769104) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 123159664312364) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 76972189941772) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 801717706734059532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 927827290380140572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 8855419039062914973748) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1004413780195098684) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 7969840197942238478356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 8117513246216660074546) (lf 11208351879)) (node (lf 1053944579064422538) (lf 123157382332456) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7315496973) (lf 963882476215369804) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132188991568) (lf 7453115184498247565320) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512728584) (lf 95663149137955) (lf 1098993765584617552) (lf 10035389081661512728584)) (node (lf 134702859460787) (lf 123157382332460) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 1080987070501879898) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 8560181037701221892104) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942537) (lf 8043699229632225706000) (lf 14563942537) (lf 14563942537)) (node (lf 102816351084699) (lf 837765193840148526) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 1004411578487455764) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056891) (lf 9002902897670079692812) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 1008918478931460150) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004421477447696454) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 1044916484390387732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403029131) (lf 3162467) (lf 1044936275599687736) (lf 10403029131)) (node (lf 96218744414351) (lf 918839882200645672) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 1135030265090900044) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7969660047360073564168) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 7526974222785304559632) (lf 1044953868054364248) (lf 14161191059)) (node (lf 31339772796967) (lf 123157785034796) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 115461539487826) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238713) (lf 9002983960264349253640) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 8043744265628499492880) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 7084387492795500675124) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 9003001976861882023948) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 9150449837458353291292) (lf 4362346513) (lf 4362346513)) (node (lf 860231) (lf 9150449853951027707962) (lf 860231) (lf 860231)) (node (lf 136355080093924) (lf 122609103372362) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8560118005998136262698) (lf 1204357)) (node (lf 1368103) (lf 1008923974744850460) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 927847081992372288) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016382146554406048989228) (lf 115455969452114) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3277173) (lf 9002956967253887303740) (lf 112709673787525)) (node (lf 100617462112403) (lf 138546787287080) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470404365078758055954) (lf 9150666037728258162766) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135043461982863588) (lf 7305712368694143107080) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12147925125) (lf 79170474704912) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 963883575726948396) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 122604674187272) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 6936723446222775697420) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 85767544438812) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 8855364995867386429492) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876163) (lf 1044932977064927282) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 8117369114535909539860) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122437) (lf 3539273) (lf 1098971775352274986) (lf 1122437)) (node (lf 1333122668064743432) (lf 117653515894824) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7315497035) (lf 1008926176184057920) (lf 7315497035) (lf 7315497035)) (node (lf 16040943823) (lf 127558314983528) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3473789) (lf 9003002008747719229510) (lf 13892722831)) (node (lf 64324987412501) (lf 864786790262095916) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433491) (lf 1135039055815114836) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659209) (lf 9150395787665754980368) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 123159932780588) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 990868890211549196) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 7969822179145682452492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 123155771654172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 1135030263480287284) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 1004418178241675324) (lf 1908965) (lf 1908965)) (node (lf 3440913) (lf 891794095449096212) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 1044932977333436466) (lf 13356032135)) (node (lf 59927477723149) (lf 864791188308672552) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765629642) (lf 1117004865827668044) (lf 14765629642) (lf 14765629642)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 112163272949836) (lf 120953527566416) (lf 88520417976457)) (node (lf 12685090997) (lf 864791188308672556) (lf 12685090997) (lf 12685090997)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 909801898767892488) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972865490509791368) (lf 9298077826646756917264) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029098) (lf 927837186387722286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890863261) (lf 945837291984273428) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007735) (lf 909804097791148044) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 9150404801462079504412) (lf 1826977) (lf 1826977)) (node (lf 1459221260487196676) (lf 1080963973643927606) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1908841) (lf 108858899685446) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 8117513229723985657876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624270987) (lf 3342691) (lf 945857084065988664) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1116998268757737512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 981897974504915022) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867109) (lf 9002677715489687502856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 9297861653864642740240) (lf 1098999263142969436) (lf 14161240211)) (node (lf 135802102669491) (lf 918839882200645676) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 12818677855) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956054201) (lf 9003056017858387312648) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111115) (lf 9298122862643030704144) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977629) (lf 9297996781644673400884) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 122606687223846) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 6272640663966070390804) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 7896125283639350624284) (lf 15100813469) (lf 15100813469)) (node (lf 729169) (lf 9298077849736501100602) (lf 729169) (lf 729169)) (node (lf 7315742795) (lf 118753631862864) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 828753596270444582) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 8560136020396645777450) (lf 1204363)) (node (lf 127005338427527) (lf 1080987066341130268) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 9298086860234290741312) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 990910671653404760) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 9003002003250161090620) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 1117010363385823272) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 123159664312404) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 8560090965708674318344) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838659603) (lf 1116971880478507024) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023605) (lf 1135020364117164076) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 6789167508031340363788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 1116978477548240924) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730676) (lf 123157382594612) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990891) (lf 1004406083345154104) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 828743700665794580) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3440975) (lf 8117459203021131530290) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 136347495268392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 9150666030031676768320) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 134155384815724) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3383707) (lf 972888576092667978) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 963865983540641836) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7852466261) (lf 9150566962934502342742) (lf 7852466261) (lf 7852466261)) (node (lf 9150697582724241866934) (lf 7969840191345168711688) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563860617) (lf 7527109330774125920272) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 136354475212844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 122604942622732) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 846753701128798220) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 7527055294175667142684) (lf 778273) (lf 778273)) (node (lf 11806492703664705601568) (lf 9297996782744185028662) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 122608163848252) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 909808493958610964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3440987) (lf 846777892263657528) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 1080963973643681832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960038027404) (lf 8855401037858544992332) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 6272559592575707807752) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 15033983060) (lf 134148204101712) (lf 720655664502898824)) (node (lf 16443187381) (lf 963870381587218476) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415303) (lf 105012488036360) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 1044909887320621064) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 972878685320413320) (lf 8855364976076177129488) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548349) (lf 1080959575597416494) (lf 1548349) (lf 1548349)) (node (lf 1008927827197264028) (lf 1004423673115541524) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974943) (lf 1044912086343876620) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 7896044218846057807900) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 1008923976489680950) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 111057050402890) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 8560262109091584475156) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3309933) (lf 9003002001051137835064) (lf 1155085)) (node (lf 16174817425) (lf 963882476215304232) (lf 16174817425) (lf 16174817425)) (node (lf 5436465229) (lf 1135020364117213262) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 837748699420753936) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 981890277923356716) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 891787499385962504) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812229816) (lf 6567707499954620760076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 9298140877041540218896) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 7896071253637961613364) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345441441) (lf 1044957720237375526) (lf 141302345441441) (lf 141302345441441)) (node (lf 1958079) (lf 9002758786880050085908) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 9298077833243826683932) (lf 12953329809) (lf 12953329809)) (node (lf 729097) (lf 1135009369000935482) (lf 729097) (lf 729097)) (node (lf 16040943819) (lf 127550328922192) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 909818391442309158) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 945849385739747370) (lf 872488965)) (node (lf 126456052375686) (lf 95660598984744) (lf 126456052375686) (lf 126456052375686)) (node (lf 8634004080183119200394) (lf 1080969471202066496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 122610042896472) (lf 7584210991) (lf 7584210991))) (node (node (lf 918820095555379332) (lf 3506553) (lf 909835981749305414) (lf 918820095555379332)) (node (lf 1089971177462849682) (lf 1117012562409111592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 981902380672499858) (lf 123159932780628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 7305739390291907379208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237127) (lf 7084360451406527102992) (lf 1237127) (lf 1237127)) (node (lf 12416639157) (lf 131948912214060) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 1004403881369075724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 9002776796880513089548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 819740897712635932) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 1008923976355463220) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 990893079467360312) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 828743702544842772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 972875381953134642) (lf 9597689991)) (node (lf 102266259726474) (lf 819754091852234792) (lf 102266259726474) (lf 102266259726474)) (node (lf 59929625501773) (lf 1008919579919499340) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323242088) (lf 6567671468958578475016) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 3539327) (lf 1098989367538319434) (lf 44531361882121)) (node (lf 101716973740181) (lf 837768490630152236) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045589) (lf 1135030265761988694) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 9002857859474782650376) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416360585) (lf 9298023783451228373008) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393267) (lf 1135043453861691436) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788570325020) (lf 860280997248581652) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1153060609606975676) (lf 846753703007846412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 188431) (lf 810733700471226396) (lf 188431) (lf 188431)) (node (lf 17248559293) (lf 9150449851752004452406) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 122608834707526) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 909808495837659156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 9002902921859335503928) (lf 2885787659)) (node (lf 16040452267) (lf 918836583665713192) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806795) (lf 8855419052257054507084) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 7305577260705321746440) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 702640709391581200) (lf 9003002015344788996178) (lf 5570453523)) (node (lf 134702859460757) (lf 864793387331960876) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 105014769737770) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 945830695786921992) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 123154966675472) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1008926174976098350) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232406172) (lf 122605479493652) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105591) (lf 8560262104693537964044) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 7527136358968959959068) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 1117015865104990262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1004423676739420234) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 990873289130475540) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 891816085681651772) (lf 42334217707533)) (node (lf 131954281660560) (lf 1135019264605519912) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583965261) (lf 9150548944137946316878) (lf 7583965261) (lf 7583965261)) (node (lf 112434676543674628493180980) (lf 7305676339897124077576) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645083369476) (lf 1080943082922639376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 1135012667535654956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 945830694914506760) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 666609716033650700) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 9298023803242437673012) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 93464864358442) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 765693305882492948) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 9150512887853136592924) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1008926175781404730) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 134148203995216) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 8560262118987189125158) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3473723) (lf 6936804527508742930474) (lf 9518673074317735018500)) (node (lf 1867908) (lf 1116978477548601372) (lf 1867908) (lf 1867908)) (node (lf 12175256455500821782538) (lf 1008918479602548800) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129722466349) (lf 1004423677276291154) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3539313) (lf 1044938474622943292) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 15033073704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 1080987069696573518) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 9002776794681489833992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 837748699420786704) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 1117004865827602476) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 1044909887320743944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 864776894657396764) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021045) (lf 9298077846437966217268) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892581) (lf 97862910869554) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 801722102901522452) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3424585) (lf 972870985248866346) (lf 172037)) (node (lf 57728185999369) (lf 112155286667304) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140427) (lf 8855401031261475225664) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 120953527591004) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3391869) (lf 1098987168514834502) (lf 9731956875)) (node (lf 64325255864371) (lf 1135039055815114792) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 136354475212884) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 8117396129536604045320) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 8043591143241168617488) (lf 12282159239) (lf 12282159239)) (node (lf 12953526453) (lf 1080981565829988396) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 945832893937762316) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 6936804511016068513804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 85767544471580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 9150566944242804670516) (lf 1564859) (lf 1564859)) (node (lf 893029) (lf 103360469008444) (lf 893029) (lf 893029)) (node (lf 3326221) (lf 8560136008302017871892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 9002956961756329164850) (lf 13355835527)) (node (lf 33538124898317) (lf 1080962874132037672) (lf 33538124898317) (lf 33538124898317)) (node (lf 59929625468941) (lf 981896874993287244) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 630578719991365640) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035389081661512712200) (lf 123157382332451) (lf 1044953867785797712) (lf 10035389081661512712200)) (node (lf 12148170901) (lf 1080962874132037676) (lf 12148170901) (lf 12148170901)) (node (lf 65426781003799) (lf 1117015867520909402) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 891787500258377736) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14564139169) (lf 1008918476381323280) (lf 14564139169) (lf 14564139169)) (node (lf 138001260109979) (lf 864786791604420654) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 1004413777510744084) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 909804095912099852) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 7527091322972686172188) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9150503894947532996662) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 81371108868116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 101162318168120) (lf 11476770955)) (node (lf 131403384971431) (lf 105558753935400) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 9150666036628746534988) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 8117233999950018412552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 702640712344371216) (lf 9003056061838852423768) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1080966172666970156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 118760074371160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 990866692060708872) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627475) (lf 1008923973939544080) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 7527109350565335220276) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 860288695038050342) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 1044912086612508684) (lf 2056431) (lf 2056431))) (node (node (lf 1319069) (lf 9298023790048298139676) (lf 1319069) (lf 1319069)) (node (lf 581641) (lf 9298023806540972556346) (lf 581641) (lf 581641)) (node (lf 136355549880550) (lf 1099000918181838922) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440943) (lf 8560054953404329705510) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 828755797172748330) (lf 1597573)) (node (lf 30239724216359) (lf 8855401011470265925660) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 7896134310629814681664) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623630434348) (lf 122609640243282) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112710479126669) (lf 3309941) (lf 8560262131081817030716) (lf 112710479126669)) (node (lf 133602945179827) (lf 981902372551442472) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512451469814947858) (lf 9298239990318203011150) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 9298276040563618513076) (lf 801715505831755784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339626117) (lf 963849490866208784) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 123159127375916) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 1098983321566609416) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 747674509326467084) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 963856087935942684) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 9150512901047276126260) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 1044957721042681906) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 8560090972305744085012) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 828760193340211250) (lf 10000375941)) (node (lf 1400875) (lf 119852807585832) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1080987068757049408) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 1099005860212703327) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3506557) (lf 1044943972449714246) (lf 11745222795)) (node (lf 64325524332597) (lf 918829986595848236) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704933397) (lf 1135043453861691476) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 7305757404690416893960) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376981) (lf 9297969740255699828752) (lf 12416376981) (lf 12416376981)) (node (lf 1116998273120780468) (lf 1080983764853276716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 8117396131735627300876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 1080949679992438812) (lf 270363) (lf 270363)) (node (lf 11806208975238779568160) (lf 9150666023434607001652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2007269) (lf 990895278490615868) (lf 2007269) (lf 2007269)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 9003056040948131495986) (lf 7305658333200028598407)) (node (lf 1351139265865949226) (lf 918834384642424872) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 120960038027404) (lf 1135019264605585484) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 123158994116684) (lf 1098999263142838352) (lf 9731940489)) (node (lf 103916265447573) (lf 918834384642424876) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1117024664016584816) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 9002920909869565952008) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972878685320429716) (lf 927820693713305616) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150620029082) (lf 963865983540953134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 1004418175557320724) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 945832893065330700) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 7084387479601361141788) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 122608834936902) (lf 8121032807) (lf 8121032807)) (node (lf 3522847) (lf 8560235087493820203028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476885643) (lf 3178861) (lf 9002956965054864048184) (lf 11476885643)) (node (lf 12953444497) (lf 1135012667535654952) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998050958) (lf 123159127425102) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 6272640657369000624136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 79167790317584) (lf 1099005860212736104) (lf 14161436819)) (node (lf 101717107859607) (lf 927847081589604396) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 1004384089891045384) (lf 8120901719) (lf 8120901719)) (node (lf 136904835801273) (lf 1098953083654602760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698373275) (lf 1008926172962832400) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 7527136372163099492404) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474265) (lf 990883183862710310) (lf 141302345474265) (lf 141302345474265)) (node (lf 2023647) (lf 6567788569145960087572) (lf 2023647) (lf 2023647))) (node (node (lf 1319057) (lf 1008918477186629660) (lf 1319057) (lf 1319057)) (node (lf 860241) (lf 981886979388637242) (lf 860241) (lf 860241)) (node (lf 7315742763) (lf 122610042732624) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7969822193439333613606) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 9002857878166480322602) (lf 1597579)) (node (lf 100067236438150) (lf 1117015863360159772) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416439435) (lf 963875879145603136) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 1044953867785855064) (lf 7584211051) (lf 7584211051))) (node (node (lf 918813498284261508) (lf 3424633) (lf 1044938474891575356) (lf 918813498284261508)) (node (lf 133603213631667) (lf 1135024762163740712) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 1080981565829988436) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748852) (lf 801715507710803976) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838659591) (lf 1134986279256424464) (lf 5838659591) (lf 5838659591)) (node (lf 66524279119913) (lf 117653516222508) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407790235) (lf 860278797688422412) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 765688907835981836) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 1134992876326158364) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 1080962874132299828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 1004413779926663224) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 7748461254658811691028) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 8560181060790966075442) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 138546786959400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787981) (lf 9298276011418640646208) (lf 6241787981) (lf 6241787981)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3408255) (lf 111057922818122) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 123156979630124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385237) (lf 9298140915524447191126) (lf 5973385237) (lf 5973385237)) (node (lf 2039929) (lf 8117414143935113560072) (lf 2039929) (lf 2039929))) (node (node (lf 14564139159) (lf 837748701165731856) (lf 14564139159) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 138553498501164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1099000914021089292) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224522429) (lf 7969840193544191967244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 783712102706954268) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 7527136373262611120182) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1099000917242314812) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 7969903248337021779988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9731907719) (lf 3473755) (lf 891813886658396216) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 1116992771199516712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14765629580) (lf 9150548943038434689100) (lf 14765629580) (lf 14765629580)) (node (lf 16846332147) (lf 6567707497755597504520) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 131948912214051) (lf 8117540285406610391122) (lf 1204243)) (node (lf 134702591025301) (lf 123157516566572) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 105012756471820) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 74774039101448) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 9150512881256066826256) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 1116988373153251374) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 1044916484390510612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 76973062357004) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 1008908581581832220) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 8855401025763917086774) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 122609103142986) (lf 7584161833) (lf 7584161833)) (node (lf 3506473) (lf 972858890620960788) (lf 3506473) (lf 3506473)))) (node (node (node (lf 15944059559941) (lf 3342701) (lf 1044936275868319800) (lf 15944059559941)) (node (lf 12886327440) (lf 123158993141800) (lf 12886327440) (lf 12886327440)) (node (lf 7583965263) (lf 8043744299713359953998) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 747672312182259720) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182836931262867980292) (lf 918813493921382416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 123158187737132) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 1004411577682149384) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 6936642381429482881036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 1080987065535823888) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 8043645206227906461748) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942040) (lf 105014501408806) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 6567806583544469602324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 927827290783072284) (lf 15100813457) (lf 15100813457)) (node (lf 860169) (lf 8043744288718243676218) (lf 860169) (lf 860169)) (node (lf 16040943787) (lf 127558314950736) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 1044926379995037734) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1044928579018293290) (lf 1409359877)) (node (lf 1035927981531652230) (lf 98959536521256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 1116998268757901376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 1098997064119607384) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 3539321) (lf 945864778902536262) (lf 1171471)) (node (lf 1089973376486105234) (lf 131956428636200) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1089988771729391762) (lf 1080983764853276756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 7453313342881852227592) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 7527082309176361648144) (lf 1499287) (lf 1499287)) (node (lf 136901614297269) (lf 136347495596076) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 846753702135431180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 6936777489418304241676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 837755296490553372) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 8855401024664405458996) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1044936275599810616) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 1044932977064804402) (lf 10134560903)) (node (lf 128655344124075) (lf 864790088797028392) (lf 128655344124075) (lf 128655344124075)) (node (lf 59928820162573) (lf 8855365009061525962828) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992464) (lf 6789032397843495747592) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035172900632860393480) (lf 107212048072720) (lf 990907372917112912) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 864790088797028396) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433429) (lf 9150666042126304673878) (lf 7852433429) (lf 7852433429)) (node (lf 70926621122617) (lf 891787498379329544) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14563844233) (lf 7600977371862391160848) (lf 14563844233) (lf 14563844233)) (node (lf 103916399583387) (lf 810743596075876398) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977997) (lf 1004400583371014164) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606779068) (lf 9002857861673805905932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778263) (lf 1008905283046899740) (lf 778263) (lf 778263)) (node (lf 17248559289) (lf 9298023804341949300790) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 945864779774967878) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 945837291111841812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 909828287046959160) (lf 5033271307)) (node (lf 11745419407) (lf 102260219002920) (lf 11745419407) (lf 11745419407)) (node (lf 100949364644900102929465358) (lf 9150566957436944203852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 7453151213295266594824) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 702640709660016656) (lf 9003056058540317540434) (lf 10134659219)) (node (lf 16443154581) (lf 918836583665713196) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571270) (lf 105015306608690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 9002956938666584981512) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 1080943082922999824) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 7084369478396991160372) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1098959680724262932) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 972854492574449676) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 864776895999770652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 7527136375461634375738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 1044946171204460618) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 9003001981259928535060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 8560181066288524214332) (lf 42334217805837)) (node (lf 131954281660560) (lf 113255335444520) (lf 131954281660560) (lf 131954281660560)) (node (lf 5436448785) (lf 9298122896727891165262) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028083) (lf 765686708812726280) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371454885892) (lf 1116971880478474256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 927853678659469356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 1004418174752014344) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 7748299120674179547148) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 85764860084252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187765) (lf 918833285667848244) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564909216) (lf 1004418177033715754) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067521) (lf 7748398204264028389396) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 963856087936303132) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 1135030263882940474) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 134155384815696) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 1044926380263669798) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p34048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a68f9888ea4cf171c2df86f284d71ddc13581dea4cb01342e483dea4c702cc0578018a4c3003c2c68206a4bf0ea4354811f05fd3f2e25a84ad097e3f2a24fc3c9093d3dc625684bf1ee14976016923724b7161c10352598b7e4464004821ca4af05640bf525582da029c0ef47c790361f1a929c15d0e02121c282525183de052a927c709069949362b5856709f5492e2df85e4a493189c312859a9d6f0ea408f82fa912f226444b4e4d9d6e39340bc817b1c6d393673381751c993ade72d8e4102ee3ada923c2610c8e09e2922cfdf095e4372917c75d0eca1cea24fc665093d3fee91789e513b20d644d84f759eea12bc7fd508d9f5612bc846449f81de127a921c3c70bfa166a917d22f15f60d6c574434f874e0d3a920c1c5039e052a91fc1cd03b6052a91ec0e5094148ee9199236a4731d7c39f52378082087291ac5690ad6126a919c5c70b861dda143c1ff050d48c60f3814aa45f0d941b88be4a45b0f24072849ea4571c241a7518f8f12463a914c78d0785489e1e4849ea2031dc43b79100a44b07bc0a95223823e0c02910c3c50b7a0f6a90fc5bf043144ae1d281f1071a0f0a3f2d12b0fc948760508256a43707a41c48551242d0d461d38350a4330e9c3848350a42f058c0d452158bfa01cc12152138ef619c439252118b5e0b24105520f8c6618bc2cd520d83fa017411b457f8f2a15fa3edc24b0fb5482e1fb83e721513d2e7a5920b085a3d8a905c42b1e973d342208f4aa413448c3d052078eca1d6c37c52058efa1c92901c12109c548061d386570cb60d4a8ffc02523f147f60e281cf029947ee0fe8061046d47e62d383cc8fb711142d385ef03fa017401282370fb60f32411c861104547de0e281cf02a547d62d7868ea3e721843dd51f18c92191c3bb51ef8062080a8f6c031041547ae39c8690a3d320943dec80d0f79479e3b3875b0b5a192a76dcedb095a3ba28f2c58f0b221c528f1c5890b161c52885c5c92215478607a817e842b1dac3b3821504d911be2b380ad08dd477e1d2879903f20f0a8eec7990af9476e30e83a3014209528ecc8a7115221f28ebc61d0c0a19028eac77f0765474e16f91c4a3a310ec05e8946803b017400e51cf8b4a1c6c30851cd8fde1ed28e5d1ad0f0e1dda8e4c3c50ada15ac1ef51c38f32470a375c6d90dd61dda3f7c8a10fdd471e16991c5806608228e1c56703f215fa8e0c1ef237f02b406a41558b4e16a486a415182a2071c0aa51bd81de128a173c3a105cd46ee130821aa37301a420d51b7892e31b28dac8b50fc946ce0e581dd01a91f0645487c0a36307c48d7c12102a5466634f9198a35b1c14381859a813b17d431b40998132002c04e50b780d210727a3cf47085e10b47ab4f47a16e11147a34ecb9dae10b476551ab8372030a55ac7070a921cfa487c90f04de2ad28d4c15b0a0d469e30e820f04ad44de2b680b7226d4696034841ea3473b5c2228e46a34311042218f56a33f3d4c22290cca33b16b48cdc031040d46661d0820f0c3a095c0de82e8a32f00bc06f8018a32b047c0f8832102a5464e380815d066946461d38711231f18943bb518d8ad20e9c3898776a3171994077829c835b19542cd86a50d2506ae0d581c5035945fe2c2917f0c21462615684bf01b203fa451c1ef01a91e7e451879ea2bb3cb48ae900a8df71c243bb46f78df61d7437b51878342026a8c2c7890e75460e383873a888f1c642238610803b007421f80bd010146062c2917f90de2284432517d8e3212f433e517b8bda18328bcc029019e025a8bbc5ef049618328bac71b0b0145ce1518202a2d300b48b451718126061c0c981dea2df0cfc0ef516d903e21c64488870a2d718e413d5169819e024a8b3c197019a024a8b2c5890481455e38d867c8fb7455c3ed516390de18323cec79d111a19f28b0c6b302560bfa8afc339053d45761259072a2b716b4830d06122b30fbc838482f905e455e450881ca2ab0044005805aa2a704e409681dea2a316a401384bf0799453e25880db01fd4536359812b09c51ee643c87b8a29720bc45087a0a2931b4436e8776a28f1b343fd88b511254516383851ca28716b4102514180ce024a89fc5670afd44f636b913b8dd21dda309c3c722750bbe177860f809208722c0c6130b02183a89dc5fd00e6107206fc0e101be077a89cc7ef1142222289bc63508dd1d0e2b6863508e51d063a0875b0e8544d60258018a2130b2c8845133823e0c740a551318ada11ba897d10f03bd444e88987daa25b1d6432188b3225722d443d5129914220ba893c2df224b16bc104512391421f6a890c0150221447e09081dea23b0b6410148418f3a210288dc2d3040544662d68206a22f184488ac82f2227228443747f18fe21f7644887dc8f5f220c3d75111824a04a400c4123824e048c00c510f823a046c00c510d8e0e059428e44498c1201f4224510b809a08725dec569081a11ba52bc801116a22921dac39d07690af615e8a4d81c60a7234bc079017d1a4634b858b0d210c1e5268315060e0c4c52b4a4d949a2ef41848a6c949b0c2c18b8a4ca213038c883c65b053944160f3811f02a5440e0b08165083d44060c5819503bd43fe0e481d1035143f625c84a920dd43ee1f283f707e63b0a87cc7630eb6058c1a750f788ee30f287ac47f08ea254a879c0450092077a878c02f0221) (ReplayFast.packedGroup 6 0x46d4400929904a94ade0f6854d0af922b63028ac88e931bf43be8727115e22b441588810a0e18f41fe861508dd19160b787130a3d18fe32287490c7d4ad60f192b38f0a0ed2958c5430af94abe32a8692a55b027c0558b430c3a08c412a47e38f62205a127c24f0fc62eac84ec54f21391f8e3f18baaa55700b410552a9823e0cba953c5ab0bc94a964408642a54305640c0529f80d2026a3f1c9c103e61f8c0f9824f14920d5494f892d254215f2951c61b07a21182950c1e10a9615045c28ba700f6056c0c087c30f5e014c23f80c6a53f07cc2be824f0a962e145cc8541174e056c0f98a4906aa44fc27a8ba1090e2b2403f929f16f6078c0c087bf0f82214440885050e8a0ed294fc38304ea09bc5b58baf168622842eb847d0c0e187442b88810c7d4a5e40c8886a3bb07dc2be4251805a4772127cbab049e148c128909d83da15f27bac8272535093e5d58251049e2dec1ca8163074e2b245d9877f03ce0d542b3909d125a07947ba83b5252e00fc408805b111a04240d285430a9a2e9c5c286fd0c121c9a84ec56703ce4a7484e80cb227e04d40ef529d834215f284ec1e70afa079c2a1854d174e2e1489f80d5238213d405480a7171e106c1ec8ba108ea0ffc1e8909ca5370f441fd424f849e2eaa94cc1b9066d093e128838116d62b245d98355049e24b48c78f74a52f06340149295807e016a7baca4900a609448f78205040616bc0198f750a9a2e1423f91a284a32ecc4e0929104a20e6a3f0c15b0dfa121c2824251975607c45248bb313820d54128892d00a62b2403c918f23de450c94a425184ea09bc5d78ac916861df42eb86050c3a18f443e87e1111a0944393807f0dfa2e145d3853f10c54a5672383ef1c9d3dd67748f751ccd4a4e1dc839aa52314d45cc528f8c46095a946c5bf246d4a2e2de85e4a51303148ea8642a50f0604942c0c725071ebc3e152819082208293fc6fd0a0947668ec8726a4ab212c265525383ae054a911c1f3227d487604781a4a3ff07b489f47cd90461f328eec5ad041500fe01e803f03bd1f8e291857c849f09d4127877d175d093e37f826f04ea2d0c5d782310c0a093c39387e31161475e061864123ab1ecc44351a98fc209428d0c62908e1467e314864a90b31bf442c5199814603128c7c02d040546264008334a2fb03bc332829ea2e300240098110a2cf1c942d2872684d70eac13548bd805e45c245dc3a9244522e61889198916f1df48eb48b58b4a45f2223c5a5088d22a68d0919e8d2f078434b48a78ad24952450c56124a5226622291fe91231c148c7488387464872431c56723b921861ce91d4803b092c00e48598ac246a240dc02922cd0ede013918887430e741db42558746095211bc1fd046d08d60fe823485d30e8417442578746095a144c1ff05110ece1ce83b287630e741d843af873a0eba283c5610a0d117e2b2845e8a07158428147c990361f2240cc81b1031202e40d880a8fdb206c3f647e390361f8a3ecc81b0fb11ece40d87b28f8b218c3e2483390c620ca41cc863107120ae43188588f63218c3d8480d90c620aa3d3c80d0f4d1fd640687f48f4b21843d2484390c2210a440c883110120de44188369053220c41447e991061fa23eac8830fa9211e44c88468ff322643fc484b9132212a413c899104d223645488a690a722a442948039152200a3f0c8a90fc121a645a88688f3722d43cd4851916a2142400c8b510011fee45a87fa90f321e4446485f90f2217a42ec89110b920c644888308f4722443d1486591422192003c8a1000d20f6450883c8eb322f43ac48b3916e1d62436c8bb0eb121ae45c875890d322cc3ac458590d21612433c8670b09219643285848f9f21b42c247cd90d616120e1c7cd03851f263e781c28f371f240e140078f36001a93ec457083d0cd61cf8334866f0e7c19b45058ac21412264c5630991132e2b184ca899b158c26644618aca118287bc47d21ed493e1d3924ea28b15a48a2457f8ace15fa914c3a5245148e63b39238a40715ac901522b874e48aa90dc08f243548f61e4923ca2570c9c89551fb8be647ea10ac0b3042946e61e391b8a37b19948de51a5878e46928c9c39f232542de1e390b6a21b1524886511b8066446a136c3ab04d911ce2b684728a3315a428c4421878e108220dc3c7083510661e3841888db15b4236446b8ada11aa238c56d08e10bf61d482fc86030ea4180430387520c0a24dc3c909350d4e1d38352869b0e9c1a6434b874e0d2a251c3c9094512761e4849c87bb0f141ee44e78ad6139a272c56b09c9138e2b584e285f70ea417d42ff87520bfa1efc3c507bd0f6e1e283da87af0f141eb43d9878a0f6220ec3c70839107e1e3841e89430f2425044df8ad6137a270c56b09c10f0e1d283c28af7159c2bd4bbd8c522ef2290c5690a4114762b4851c8a3715a428d451f8ad2147a881c3c7220515e62b385788aef159c2bb457d8ace15f2932c3c524c9497e192925ea46b0f2491a51d38b5e474a8a6c56b229945861d491608f97011410d47bb8f96070a347c8610f7603f22f0c5ab0bc2164434747d391321f4a93dc527173149e63ff884f90c6213a3fec8990ff949de3898ba6a4eb058c0d14209842e08640048587041149ce1b98ac8a4e3208c4474f75897e2e627b8cf711ee949be13a892ca4db096c935c06b0481)) (q (ReplayFast.packedGroup 6 0x14dc04c8f3890b324b479e8bab10b22ebc8d3c7952575216679e89c10e922dec0f192d1102e1f14415822f08f62e3c8d3807525220dd40f1885903024c7c0ad930b24ee2daa8d3c9c1252208bc23d8b8f1e7a27043a48b7b03c64b4440b882b10b2114a79ecbab13821d245bd81e325a2204444688170f8a20ac3bf8375045e4b345a1c47f17091d268f78b4304ea2ebc4e0822f17561d2498292c28e93093c5648275175e2ecc1be86050e922e14524c07f1e791d265648275175e2ecc302837d14921e6411781f50afa148c29f8ba702b611dc2eb8749171d2d8e3e08180968724b44e08b63176647bc5a14b63975607e41178449175e1e5c5d5857d0a9649bc5c24b4383e211245d7824f0f2e2b241be807914920f0c5d591c300a605247204449890608be8f7925524f608bc5bd8ac9089249540f4824f17661dfc1b98f3517564d345d386fd16862ebc139879525e215f489f852326221c9c5cc81af115e20ac27a8505090e2e825a1cbb3045e2dec5648373049e4d1a117d1ef24aa49ec224925503d22ecc117918f01a9232608f814e845f112413a8baf04de2d0c56488b710f646d4302877d0746292492a81e9049e232404f81d1014e02a495692db234e068c5b5822f16c60d2c14a803300314d360b285430351495692a8b8507962e629a4c5890b2a1a4a99dc5af040949562249255260a2eaa978c24b2022459610182050016459292ac9c1176649545c28bb3049e2b241be86092111495692a89c1049e2b241be933aa4ab27049788523049e078c5d58b7b0a7e477c8e18ba724aa2e62978c523138211245d5853f174e1bf4564837d263a2dec137827516864bc45d7531da5a21dfc40b881110561f1444692cca5e318143be91d9116d112698e844924f742745d54833845e0d42224d31d1592093c5d9934916f60dcc5d581ed089215f43ca9347175d11265d9934916f624b40f28ac906e61dfc93d807525da028c5c792f1168644dc5d583fd076a205c419931d0a4615342248b84a4f72b245d9934916f60dcc496931d049e3cd45d5807d24f62e129a4d1ef263a07ac5d98ac9125a093c5d591df0f32470c2be854d170a01f479a836716d6058c0a081a2a63b2b24496824f138201e498e8bb3269a2ebc3c4934916f60dc479a80991756152c9a8c73f0e821d9c381864b269f16ac349534da63a2ecc564892d138201e40f0934916f60dc43c292ed03724cfc5d585230f164aea9a5c54b0af94d268f78ac9125a270403c824f14922eac8ef91c300a60524723531d959224b44e08079049e4c741be8b7b14922eac8ef91c300a6052475853478c0a42229a2c1ed0a9a4c529a1c4870a0549ee0f6824f0a9a06a490b816516d62e9c1ae927b21094d0619091dea67f0ed40c0933d8f8a205a98ec92d03c24b4440b87c50f620dd498e80c3110e2d0c05185370a5e2e3c5c292b9174d4cee9489084a13b1e2c84e53398242139a99bc5ad0bc94c5e0ac9316a34f18748d387e50c814cd60af816100314c5e1b49316a617055c0ad930a905b1ecc41653338cb248b28eac5d700a618fc8ea80c683871ebc0e153318bae014c944521982c64862997c75d0eca1cfa996c61126571e9c43b53298d561dda22fc62308bd4c9e32f877684ab188c12a532583d6485a991c02501054c86050861d23ad4c7e0ac835b03014b461ba92d0a63b0284061531b8066052a98cc159262f1bfc19b53158f2a15f288fc56b223d4c4e3bf9311876a1c9c987c88d10214b7e08492dea61b212c266530b8a3e2e9a984c4f5235d4c1e0b292bca60b1e2c2a591dca60707448a25301a36a1ea297fc1d702954bf60918300a5f7029423052f98e26148297bc6a10232133297ac11f05fd4bce051846107d6190a978c0a125d94bbe0178094a5db0ed43f180c2a5d721443df52e98e4e4b9e3e388b0a5cb05743808336a5c7060494180c2849f093c5d552e182ba141a96fc103003121661fe840d10b22e9a96ec1c903ae053296dc09f015a09543118b8ea5b316fc8d5c0410435221e8d58180849f221c3ca824ea5af18ac32552d58b7e086a969c7e307694b463bf83b4a59b148c29f8ba71732056c37e850502fe12c439252c7a50602fa92ac4e9036213d41908ba116c6121c3f086a124aa2152937c47f24dd221e4438baaa19b059428f48ad80a60312443d0cd049e1d7c3ae8779175e29241aa878b0f322ecc5bd92c70a9a4b34443892d03ca014c1da88170f62031c03a8456910f15340f685790bae023c4568885110e20e440c92b3076206cc182830d16c613d408f830117424a8c5c780ad08e246fc02192cf8b920f72456c8ad0c7d4b3686692c70a9a07b412787990f162ebc2bc847709062e3c496808f237e04fc0d2816307294b2e0d292c983a20352963c24f0f321e2c1cd52b5a56a120c49652b593822dec95a8817105611dc5c7846f07fa10345d392c582b614bc95fc6fd0a0d43365d58a49175e093c3bc8b850f161e6495f8b7b1766180c1aa92c50bae18fc443881907620c141868b63023e4b1c5cc853121994b1e0f6819f0ade053a962cbaf258711f45c252c18a46150c5d38b990dfa121c3938503105622ba95fcb7b1766180c1aa89c10a6e4ad44088815111a2204393874f08fa190295ec40d0a3d4aee0f9857ca573103489b52998dfe22dc30e823110f6) (ReplayFast.packedGroup 6 0x4e7e32c859aa73b1b8c2ef539b8012081a9c7c3a707520eac11f938f04792f3e1868bcea733142424d539580ba02029c8c3a7075617f4039824496934e445a453938b92013410f539187520eac90f538f8b1e004410f53798022025299ed33d02fd35ee28491a49aef133c6b8c04307b9018603085f308152fd61ad837517e935a61b48adc9acf0eac1d293789acb07640e5814a9ac7196434647598fda1d625a4d3931691345e2d7820699e30e9c1d5938696934e546b38cf1074e1d8c3b883ab074a35a416d8d7b1aee345c6b28d710de61b0c5f28b490462358c9c1c23f047a162400582069acb33c46b482d9272a07640e58d39a706446268bcd1719e235a416c8d3900460b6c6bd82c11aca4e546b382a3273212fc9c84d779a2e33c46b482d91a72008c1608d6505b635ec9ca8d6705460e946bb939927224e3c512539999e20b6c2d48d7a9aef33c416d8d7b05b212fc69c4d699a2e4e546b38cf1074e072c0e983a9074a35a46bb939905be34e40d18175133a267c4d0830f06ba3fec34389b2a733345c6b48d77272a359c0e581d307520e949cc8d39034605d44ce89a1061a25fa9cccd7b272a359c67887630ee200cc88c8d710de61b0c1d383a5272f042c7fd4d77849a35da9caccf1059a0b5415d82d31ad235ec6b28d392726345c0ba84bf076e1ee441088991aed4e4e3ba876307560e948ce9378a723194406c9385061e4e329c7c65101b24e14188938d81fa49a433d538b80ba020a9c4c3330bde483293cd27905d14e1e033823ca6fb133c9165377899e4dd62de83dca127194c06e848e99e34cec9ba8d6519e235ec8498d3926ee009c25f937d0ca24e16143937f8d1e1fca9bed375055a3592849cd7b074e0ea41d2909300664dfc6b2820b054e16b46b3937d065d4e06328867aa6f3192c13c5377874e0ea406b80d905323592678d38103b2072c67891d30b5e082c016814b03b2072c9bb4cf1a7024de43b1877126fe4e149c38d710de205241fb8cf0a70f07640e586ef0b5a4aac0a65385a6f24dfc9c081d90ec6072c3b886f30b5a082c9c1c02d02954e069bc83a9074a08bc1978d67061e0c4451f537f9af60ea41d28033041616b46b8937d045e0cbc3618d66a6fb1d8c3b8937ba6f61bca9bcc76307521dc41d293751aca4de46bd82ad054e34e46b391c7065e16b49bdc1410de14de69ba8d6503b2072c1d483a523a616bc69c820b054a00b46b3832f26ef1b9c0a65125805a44929bac3a707524dce14d82990b160034105537187520eac0208216a6df0dbc43052ed83ca4bb2993c663264d4db603d81e103014dae3ca91dca6d31a7427786c4a6cf07dc2bf5365a58210829b1c1cf0a41117e052845ea6c304840a6535f811e07a40d4513583be4bc489a535d82de1c4c28e535b8f221bd29acc0a7015200629abc16102be4d5602c805700314d4e0f9934b8f164d2a3f1c7e307414d460ac934d8dfe0cd29a3c1f910c54c7e0fb913e85d31a8408c82e8a6330df41189318900b1ff44024ac986d22b22146c12300320a3417f519780ce465a98ec5d3153d4c3609584e6a617057c0d150bb9e9610bc22290baa5e303b407481dea17342e42178f5ea5d3181c3018b3ca5cb4bd408f82c3029d4b86193814aa5b7058c1c281a28a571dfc37e852b26214b361d3816303bd4b0e0b1835092af255c23c84831919255e4be847712ad49de120862d24ed4b0631a80b708e12ebe08c8baea57b08c497252198712486295ac70125c14ab64bc847919114a460b1922aa50b196c34945e982b614a48f045e78bce161c2f4488783c21ec43e288868387070c06152838052024a93dd28502f949ce2fd82428e4f1bf4393526f901205fa8c9c2852325424e07182989f4b04ac2724f3d824213925d9c163034d2ebe35082e6975710345c24ba78efa0784302807923ad2e869868834973305a40ef4b8f829601440624b858eb61d7c28f8b7b83a244c25b5c0c5250605fa5a1d2e7030120263e288089593056437f92e90301292601780928a0f0cdc283882b101124b60e8851e8e930204224c7a7104908be3a48a49045e2eac127c1ed262908be5d78449125a08bc5648b8f0e9207a45248bab0af2093c23e8b85011e46fc09f81aa959311dc1174a498e922dac4968b99159229245a14ac98e922b245a1d27b17652b265d58b6b125a1d245a18b8503d22e6413a8b7b0efe2b243048ba7171e02b4314913107fa1e54960913f09ea2e825d3c475045d2e665a18b85045e11f45d74b6b96862e1423f822e96871d242a68baa949309d49398b7a938300ac01f801890b3424c25f8fa48e9308bc42c8a49175607dc2be8795175e4b0c4e0874916f62eac1178a4910b207dc2be878b17660dd43ca8baf0ebe4ad2524c85914922eac5cc930507962e12524c52310b227043a48b7b03c62ecc1ba877f25a2205c3e28b43170a3cf45d78a4900ea4cfc98f815702b62dac9378ba6a4ef17f4898526f8ad20e9c117847517562e3c0fb8795015a18a489f81df08e2463402584d724ab17141ee4a4993821d245bd8375049e2b243048a489e7b2d0c5c2847d045d2d0e4e0874916f6078c5d98375263a2eaa42cc859168624b41278449175e1e249a84f398e0e4af25a1c859045e24b45a1854b17552166496874916f627041278bb306ea3cf442c8b8500f6))) (q (q (ReplayFast.packedGroup 6 0x5044019912722361af46d68db71b2a140432784ad0d86208443c867ba2e619ea35ec4090d7300cc88e42cf87720b3c1cd45f187ee0f941f78dbd1b6233ea280c4030ec21dbc9bd83f3249a376c7108e03095a360222dc3b90501113e01682810716080a204cd5d1a8e100c21780750ee61d842b3864b1a96114431d8c608803100c6ac84091a8e113c2008d45086736c41fb8cee880335846aa84b90b420094a0e881d225210cc02f84e90802101c22d8d4a8803234425c85a1004a50744108879103a33642b5855f0ad213fc2808d4f079246f469f81ff0ca21b0435c86bd10ca17c4200886d109e33fc1f284c899ff159c2b5856d18f123462b5856d0b6a16cc69d92651a891b0632886770e323572227cd611aaa12e420187610ace1dbc6a886f10d82329a204cd751ab201d420187690ec250442d180250886113c2048dd91bce12a432783cd103a33fc432873b08aa379438c88d099ff15ac2b685b50b6635ac9328db88813110c01284030b46017c67f83f7081133fe22180250952359c41783cc8813100c2d194111c2633fc25c8db1079a370440e91290812116c6f5444fa822113c6ec85ed1c1d113e6ba8443095201d42b3844f189136c62b5856d28093686071829e9aeb37746ba94111c0e100c3b987610ad615a471484351be6192c31d8c5d18aa121c6254d59a3a635626c7c5670ad214a462d4d7580ea114a6accd471aaa503c6a780750ed2356422993ec9ab3503c2548d4e9a1316bc16d820a8957196c07182cb053d11269c5844923f1102e16a8204800310b42f6883f108220c4410840b000247e2244c5890485100e2b585691bee36c46d084030912382c24e9235002616448e483e11b95122671684ab1bc210b4a0b848907e234246ba881d23f2009c6c78d59027e38626bace2d0b4e12ac6f0842d0bda15ac2b691290812116c6e59265008635d48e481fb0b622192201cdb1095637842b3856d080631ba6d8d4191b6235648e98e309b6312fc256942d1ab136862b4856719391e763ce88209b1f50ac1f18dca9b0310bc1e640fd81b60ac407e4d318b220a72223c24b088d12ae2b585690956382c2b68d310842005424e4d318956382c2ca9234895715a42b684ab1a6246e40348e2d0846112c2108e250b12169c2548d811ab2036c01383cd104a1ef407e82a323d936062b68569095634c48dc80690842112c71284a90b2a16243b087691b021cfc39d82dd23d9360671687df0e3e1c646d88e3105ba1a523efc567195112aea198d811b423564716824b0fbe38946c791d31c621c642558b209b1f36846ac87df0ed21d84a0f47df9b42356471694331b02092c2f785670ad21f7c0cf8d8f0e2e1ce471885a50aaa108c3088875095a208c44c4d8f8ace15a42ab47df9c5a50cc3b481d51b620d44a1a94331b02092c02e85ef0ace15a42a98557084605cc0858103004a020c3ef87a71b1e21dc14f91cf0cb638c2a1ac7690ec2474c39e54338ad215b4a14c0730bfa10829f9c65b053d36867168da101f3008c06d84af01f21ee441088989b43159c2b4817302ee05d47128db11b4238c439c85569b4305dc7128173282e12c4a198da11c321314a118dca9b4305dc71281730ace15a42aa81751b62108c6fb942922a20ac415688251b42363c3d381491a1200749f98d80a867159c2b494318e2e155aa17c011012550b6a088e0aa85715ac2b683f507b2010c68454298ad615a401385a922a2209441087bd10f203f433e80d701b619342518e0aa84f16bc8f654258ad615a4a0554238ad615a42b683d707b2163ca10c0110841507e8e9873aa83b110c1e65269a4d219f2a0dc73f05a21cea12ac0a504a9505ea0b87730ec2192aa0cc4bf095e38c4a078e0aa54b4a941d054179bee159c2b5856d18f211dc65c52a5a54a2052a0ad30f0e49504e2528d29282315ac2b4940ca81f196491a540d81ca1272a05c3c9237950261668204a80f0b648e2540580860f62a01c71302de0d42988c77f0dfa4c429d3c5a7274d4b3e02692cea8030e1c91546fb8f121bea9ffc0d90ca20ab407e91cda39a0a229fed2f1244d4b260e292c8a7f71e448ee53f98662090a9fbc6ef0bc9359e02f84331acd4fd62ca8242a7e70ce490a484390861fca9f8c78f0de24fbe3b6864aa7db1214291851909fe10cc62353eb8bfa107a9f4c05f086a02029f3c78f0eed4f960a3813703bd4f8e2a981650ab94f860b28520a7bf017c2f693dea41b17bc125920ca7bf10d420453dd8d161cf29edc07100e60d42986c6b326194f66008841ca22f017c2f68435222e1022942c2cb25094f5e284923ca7ab1e0c9e9c3b327861b229e8c2d10d214f3e968879b101d47ae16886e723d54cfe0f1933ea79b03743298490a79710b42f68610a793036407b53c7800a0a229e2c35d157d4f0e40c889e9af7112c6bd53c185121fd43e753bf8f061b249dec89f10320e829ddc37515d54ee622091f88d1f19f4347888ea76f16242ca868ca70b03640139384a76b0da45f053b3904a1ef407e53b18f7203f29d7c00d002a025a9d6c011012d4eae2c8858b0bc94ea6006801501294e9e1e6916d0c19455e258864f22ad4e96361867a888f17bc2234d6789fe102a5a4c7750ec62d246b3539590ea1e949ca53898c9609fa3efd3890fbe1e949c553a38cb2489a9d0c0db01f9) (ReplayFast.packedGroup 6 0x18c46dc54df935e0dd459d40178ef619bc364400f801e005c04d54dd8cfe1ceaa6dc37b1341536627184df02520f6aa6bc3c9078a137aa6ac0090022534e0c7809aa9a30c3ca2054cf851e4bd2a66cb3509de2c925d0cba109de13ac58f4ba1962e13c4594474788f2028c5d046cf8ba6176451946cb8d9e1d1c36554cb82ca1282a64c75f0eda1a2419586f2a98f05940d254c586ba1bfca61c66f0e49530605c81dea97f19cc3388a8ca97b1d34909412589ca049426f54bb98d219cc5c354b9a18e0f9485054b78a42073c2734ba182322e82973c72525ce05faa5ac675045d52ce338866f14852e861e886a1174152c658784751605415e83283e520ad52be1ba89aca95b152486654ab86ee1dec33886090a6e060c973872aa95311e423f8afea94f005400980b8a94b0a2c8b054a387ee407aa50c1f92695527e1c693dca93b0464265549b86461bcaa4cce4707ee3d52a4bc383071a0a7a5d0cba108c1049609284a0a92b0a2ca0052a186ca4a82a49c51f0a3205a49135491a47a480aa47c88d112952362a0851ea41706f423050fba41643eaa45d4791dad522623b8c10a90f03ac0ef5485815a01940348ddb28b211b26aec523089916362c68d5ca90710b48fc548182de059c250547f82560c025c6c92b08f22e32a3ec4ad203951ee77583e7215d51e61f390a4a28f451c1745477890611dc4855019a0320f9c73f547581d6515aa39d2f1094106be0ad8b430e4d061637785e68307060c0d78184a7bb1d9c3af93dca8e3518c02686351c592956535830f14a9457e162915ea8df41dc1fb8eaaa8db0cb42f3545180ca5142a35c2cd231d51a66258605189d519e2a2873aa8cb05bc1a95463809a086aa30c3b328bf4f0c36645018ce2140287dd0fb1dc1517676483e51dd9516e0b781650731516602584d707b9515e19d829ea8ab380c7f154538ef619c4364542f801250baa28c18d0125513e032818d0135513616282fea89713d479e5447a88e28a29ffc4bf27fd512619f8242a88f0f44516544587a21332a21cac1164219c458f54418d3e1b32a1fc043244150f60b1834ea877112c85b426784ce18daa1cd43906de0d5c575543995ba0d8c57e543780ce025aa1ac6750ce62cf2a18c0e7053950b61a892c302d6026aa15c1e90345508e02183daa83f194406c8288a83b29bc1be8986a83303646ac540f802209029fec06f0481372e2418dcaa74b503c9fe45a18b424e928abc2b322ad4b9618e92e4a5330d9c94c529d83da4a7291dd371247537860758de09b0300946c046fb874e1beaa0bc02528394f2e2d393caa5c307c497052a388ee4a8a3f0c5290fc108d612582349b1f14cc6c7535186d24d42958c1ed25614b460f192d09e73151479c530983e64c22983c547260d218e0fa8862a7f300b488c53ed815a4682895c78d225544362b4910ca72f0e541cd816306a508d602e85ef04694dee284841ea5e700cc0cf82d90221472606f81109f4b1acc7d251bd8b7216ec3bb42e78d3e0b9a8b9c543049d449e0b2851ca23b07b42bc50f592de11e46404ec580960f62761c3f107c23b0a4bbc1cf038e06924a9c95308f2120c643495392a611dc4bb4e358bea1082718c547094138b62e083da9c531dd43b6856b02521394712c04703bd388687a894708f230f270ece1d12ee11f44a34e1d890611fc6304e1988f23042705c1e90152077a701c4b9097e3f6a6fbcdf707e2380a703ce0707ca0f848694e07a1620fbc8534e0387ee0f9c8514df79bee3b541f28ebe9bef0fbc1f08ec49bc307540e98ddda64e0a7a6edc56d015a077a6ecc5631975372e30d80a3102e20543d8883911024bcc0624db98c5a166a6dbc53f081a2eac6dac57d038a072428f8db18ece44c26d1c6050efa19026cbc0a308f6186c2304d958cb61a326c9c0710a22107a6bcc067048535d63af87670e7535ae3c386f0973307bc45393550ad22e626b3c1e9011e46fa6b0c1eb07853576887814a9ab3194414342bf857e0a726aac321029d35462d782db0409102e2d7840a9a9f16bc69d4d478e7a155a6a2c19b149134fe2c38d3b805a081a686c7ef03fe219414485eb27f133fe01480cf00b533ee151933a99ef004c10e4cef80ce090266cc19b059d32662b4856d00d210825b5c5f10805129e2538c9891a30a741a946c1859a080a35ec0311a2d10060198206806f100c01b84008cf714bc64e4037806e100c33d83e507ee508c09f8cf6888f12e4223916d113119ee201867b07ca508c6e2467b87e6100a280c673195910ce01982028813121c637440188660f946a242af81ba0a22105c1e116d500de2008409055e009420180370b3e504401991d30a02082c4108dd91bce21e488d864f095a365c361867a8417100420482af006e17b402f9411088a0094201859f0ace15a42808825103e1e9c43880830c2205cca18403985be0b6439e4037804a00e468680371bca1af402f820b103a20943d380330d8204440b9842f01051b0606b80e3000e07fc6c9420b8d7a504401991d3041616742804039827e38746fd83f9080500de2b5856d007200dc6e792651af11af616f87690ec2159c2b482d90e7a042c2ab42af8812100c3b48761039a07543b786bd0d7236d40199127223638d46d186f307860abc361822f058e0d3c9cb46bd849a100c2cf8409004a)) (q (ReplayFast.packedGroup 6 0x437c2578fe28073033c007c00f2ae2557c01c925094a30c3c528557f83ee46fa5ddcbbb17bb0c3418c8bdc942f280c2788a16aad3170c10c52b3a56655ba133c5c304cd48262dc8fff8b5a178a737ce83044639ba71cce4f044638e27a4ca25146a0c3c5104a4f94f629941878a4e9cef3d2477582231ced3d2611382211ffd10fe21f84291e91007600e92090469275e4eb957e9da7428476952b3a52e55a2534ca6913220dc451846418c824acaac8c3f71c7d2eee61883111775294e5348a53061e2a82a75d4eb13f5561e72183e51c9d42c61fb83e72161560e2ec85d71955190694b864095c72bc44d3835b15c555f625c84a91dbd54f60fa838d24513e7e88792509f2f3e7c2568f96aa4b0c641888acc9d973b2c21284391d993fd62128ff4a9ab170c10d51bb8b8646ea837c4bf095e41baa0dc54502e1398ea0d8e63095a39b2a0dc4bf095e3b7a7fbc6870bc930a618c946094ab1754aa6400f81a2003c043808d14a9300699c84fa94ab466cab880390b1918ce3b3875f0e7a4f743419248801f003c31487670eda1dd43b991f10c660e44a888e2d1bed18ce00786330c52189485b86270ece1db43ba877323e203443af873d0e7e1a0c7fb8c291bed18ce31486270ece1db43ba877323e20344064936726d653546fb462f94aa2a92149caa109de2a42007d5910526003c1c8808b27ba081a007c00f18020b3401c815085270a4c89582790c5e18cc31a90b71fef0344064875f0eda3fdca9295830d0e46743794ff78eea1dcca0d94d5065604dc27d81df2afa063c2aa4fed9fda089c1108ff69fdb41941128feca93f41947f682251d4152261ad953c85271d7c068857d263e032414986330c6a53547f7cdf70b2713e42f34293852616e42f1949f04f10a4e2c9875f01a215f42a0931f291203246fb85c104f2527c14994d49d4b3a841fb90649c533fbc83882251d4930a61eb8e2d1852561c2868e28ab2344ac13c5525828204c40859524a9ab1dd43b994591c5a53540ef558f8bb2175c63354a3a9463a0c1f78e7ea9470fc4a51558dab1a3ae41f78eb0ab1b0fdc1f89086aac71d7c3b69562ab17118c04e5589a21e054aac3ce2d1852004c2505585804a4cb2ac1c1ef2af5551e332954680731d9c3af8038a65b17bc125805d265a0202abfd57f13c530063b3875f0e7a4f7460055818ece1d7c39e93dd2b0154663b3875f2a31506e3b3875f283556063418db8aaff2f8c1b28af6aafb1dd488f850d296d55ee0a58151024213ea403c3ef20ad1fa640387e904a940867ab9089048e4082abcc35b06e22b7aaa6c7832a9a0e82abbc36517bd55d63ba87732ae74bc424e4ad58d3a2b52a7ac5d30c8552263b3875f29e930a63b685c129b2546a149c62d052630a2a39c7750ee651ca614c7750c5a18c48d2948508da026ca2c800d18513f362568fcc985f52246175571859a0b54a80556f8f0a0e82320c7850c8155b663083cb194955ae1f38f42852736e41c382932455275ea7589d706b226b2ab4c7850c79559e3af876d2acb1a1c37955638d0e1bd2ab0c7850c7a4a5c95954eb86e20d6c572522ba49e53ac915555f838e075c06a552582965494086809aaabb1a74264555b8ba618f2aacd55906ba0dd44eb555997fe0d6c50c55578dfa056c297850498031a0c9074a1b999e11dc64449d994360d741ba89d89437286c1ad8c00aaab07cc3af955389ea44fa85dc2e7036e0cd27a5cf4b088642eaaa8c36317bd553e2a58456aa9b4f0c365493d927a0dec48e517da2fa4c32aa5c28517f155260148094a97b13d40a75453a97a514a390c88d0e41521ea438018aa8f03bc250554587ce3ab2aa1d0a707ce3b62aa0c10b246154fe2ab844caa270a2ca89834eaa7b1a7c1879460aa7719c4339896291db23b41b7837511c123b6476836d125d54e60e2857caa6f0f540274e199c3224ea9bcc00926f10abe32882aea96f1d9c3b694b6aa6b078ca3054578eea1dcc3b6830303be515ca43c7750ee6039ca4343b38f060eca2c9c3c50b2554ce4f18be306d230caa98c5c107bd164e1e385932a5f02b423654618f065182a96c0a9009d42861f983f51d713b4e84783f71d6909162fb82449d873b0c76983e72141431e76983f7218d54ae2d594e0aa53005414f551b8b820f5a614c1711bb5165e61484ef2a35164e2c98596aa4f17d420e51f58cb647d2a92c7750ee6548e032806303bd45be3ba87732a0e49ac8b75521808e0f6a905c69d07a2482c266551f8bee0902a8ec06f03bd546e2758c1e985330a42788c16a9ef443ca7b8018aa331cec16d873eaa2f0b041a95515830e026aa89c1cf05fd544600480110135543e6088475180d54361fb8e4aaa1719c433789bcaa13153c9b555078bee08faa82c84f102d52ae03f94aaaa0700c48a055018ece1d7c39e543d870a0a4ca1e45e986da17a2a7fc4f926cd53f610782e8a9f70d5c51154f98b72178aa7bc1050295533e18e94ce90c3078c1ba88612786005aa7ac54f07221cfa31bc5910b2a18daa79c1c709c553c62a88d74a9df0bfc17e8127043553b61a693fda7fa0d3aa75c16b0481539e3b3876d052e539c18152e78a6a4b9aa74ce3508a1165e2cb8636a3c305641b091e0a9cf073c1a954e582c60e14145834ea9c72294392526f8a6a4d441b4815924dd53862dc85de9b73) (q (ReplayFast.packedGroup 6 0x101471545398ac214e2245c5610ac6193c24540fd8b0e16b41f883ef07da0f846838e171b9235c42678e090ac6193c2b084ad091621143de813f0292355c6cf802701f9033601491a508ca01a428881df019a025270fc0690031384600992269abf15842b184ad0c9e357c8fc45398e3214e26e8c13f1a99357e940848a8b3b38cc2ce4d1180c601a489844058aca15842f68404880f017c203459dabc2357c01383f107de0fb41f08d111c5e387c6e885bd1ae2133c70884af091a210441083cd0b3a13dc2f2448d8ac2158c06d848cabcf039400c55e589ea31daaf1c795233d38ce21c8e32abc30fc468883ed027e387aaefc19d253d194e3298286abbb015c912445f814a117aa20c02d0082016a114c20f288208a43ec889eabb719fc3428db8abb30ea43548776a7d701cc9f5536d809a4db2aebc1f30af157562ee85db0b35574e35386f2aba31e54314857d039211c2879d0f3043d4db62e483daa62f1abc2725273868249ca7eec58f0b121792282c4850a0920260ac931710124db2215cfdd08563ef2a5ac66f29691976330865d0eed573e6278b7f0ce23132ae6cc3907a23112ae5c2cd228557262df821cab8f523c9094a578ef61bfc98b8a570e49571632b86550eed570e0f0837d00f20602ae0c5af0d29356632880dd1ab2210c24755bfa34a1c442fe8350915b079423c88acab7b32f41ae8bf881e30d3c07887130e1a126a947c0a5251d220e311820f110556ee3e08811075d56e635286a30b3556de1e792c0ab6b1e4c19495aca6b7047c0f986a924be0c940a784ab26b556ce19585e6ab630c9445d55af83ae11c28a5d3e922964f7aad6c38b1ac156ae3c3873a8e431d4c321463d8f021e64ad5863d0ea61d3c362857d112a148c39055ab90fe21f444b888d0d961b14182874d23be0d5439155a9a7f20352ad3c6290f12192c9fc80ad0c521e240f480d5011644643254d6b8cfe35aaaccc4db2b0b012c1ee557586ea4cfaab8c2db284d49a62d483b70ca249a2ab3c385258511262228448aac7187405081fcaa8b0f5ca8d94f58b8a1ddaa5fd1bd0bbd2e36a5f8b8ca0bb551482e520b89de482aa67c79109f215ea86fc4a90972437aa38c10902060eac93181df02c24b7a5c6c22f151619d4554454d8ba6291a0f6d4710a9a07b4a7a8b8d01560354a678579027e4d5c0d24b8d8a9a4d1c9a2828092432e3424184771241556690a826ca23b153488e553d808e0f62a7ac54d268a53d44318278aa6707941da551983ca1e146e583b48fcb187412b87e50fd553d69a2827a8fd71e04a7a445f8c46117c3f582568eb315941d186230eb2095a905c61b0f02174c321887f110a212c90547e38fc6030aa87c11f02953e767ce8fc4a41720e490552d383ca4b4c05f54cf878e1132a56c5d30d99523634e84ef288951fe96980c6a8e7016c01e804308e151c69a2808f0a9a4d1c14054638c361d1a9e2c3dd008e44c255ecabd278a2b2aa2fc04300b550f654585d31511295618c8a54a7bb1a749e0d45f074106be0f0837d00f206ba998c5f908314cb61c583271ac14bee3b3875b0c954b962ee85db23591fae41c87eaa52307cc27c81018f2244fa07dc101000603ea8fac32d064e1a4a8abc5b9273944d61ae89849f3b0f947d64a6f878a3e7252dc98714de0da452d507baab254ca839c5d70c7d41b63e68806a0c3443c5cc505f83de042c9ab81a2a0af0fcc8324807a0ae201c1f09058a0b716948ab42678bee099a806c2c923e9402e383948ca013188c97d4ff78d5a533a7ccc70d28792f1e38394ac976f1acca3f4a4f8b92518a3b9c3892521167e1e291348b2f07fc9e041fd89064cc201cc7670ebe16e47cc873c801f55c43ba87670ee61db40fe9563001e47c42f3400f801e1d7c3b9957103fa07bc5db80590072558ca9e80bb0eea1db498f859701960e1c211845708a2567c2a28f3d1c6a55d4039807122a6167c103868b1c0e3f2c5438bdd1835167e38b8a4f0b3d2ede3b3875f0eda4bd408f92e5029e0b2c39e4597801e015cab881fd2ac654f43b691bb11760e1cacf8f3d176e2f1ca5c829317ba165a5e3c7cd08ea543c5ee8a80976f4184527c3ed20ad0e1e31a862904f107f67fb81fd0c8e164a0fecff70ebe003c8ee8541260a034c06580cf2ae254f438b80bb0eea1dcc3b69567026a016409f805709ea077c8dd95751176081c2c3859d0b121a2c9ee8d71070e293c038806f03f9293e20f824303fb3d340fe87cd949e1f345db8c088f9b0c3418c8bc683fb3d340fe88070f993fde00793f90eda55c400780cf01a61dd40658773026a077c02c95672a32081c93093571732162c2aa845128e656646004bb786222eda7ccc68b1fed3cb62e194708b3f41cc7cc8f2d201641c4011859f26593e762e0859a9e9b3d1c21c8f4c8f9b169c7989585201916ce2d98439088a3caa2f9c24b201116ce833843b1e6507f6807905b1f3a41ec836907720be07f42d991510c9e17cc3e655a5888610dc79555a395a6083c559529f88964a7aad0caed2af2268a7a6c43b084a3d32851c3f307c6428aacfc0431c59567609981dea1ef0f8c1f983ed2145321e7e584b7094a3f42630d0f7190e3182acdc3e107de41fa643d0f708ea321aaccc5c108c6508aacbc04129a9217629c885d103d14b62968c9cab2b01c428a8170ab27) (ReplayFast.packedGroup 6 0x1e5423e8cbea27719bc0f9857d0f2a1e2c6e8cc5908fa33026e4c413019a30a62b285631876158c2b28c7908fa11fc63d936b12a1104e2b28563082630a420680cd1b9231f463c859d1a8631fc3378c6a9b93158c2b2929118f1104e614840d0b3a15946e4914f09e631cc25c8dc90aca30a4206914f09e631cc6e88413019a03f42ce855f19d212b4702913b0f2a179a8a7cdd11b9230a42068413019a03f42ce85650abe32243748c6f229e33a489d9185895a381289dc3c72275453e2b28c29081a31bc25c859ca277144c24a95fa9ba33724614840d019a0fbc2ce8dd10aca13cc6938c729b9330a420680cd07de16746e484f51ba315946938c6e9b9330a42b2840d09ea1adc066859d1b92322c38391850bcd37363c487769b9310342b2866f18dd350e3c591829853033433b84f50ac232742b0859d1a86331c3398ba30cde332406684e907de44ac6148c2c9b7f02b42384c298ac21d540da874106aa30a454c4d43819a13dc33b4d278972388a33bc5610ac632c433b91a7196519de2b185610b3a19dc65a8c930ac2158c658866f26a632da33bc5610ac632c49fd848312c903362ce85610ac6033433b8d271962152c6498cb70cde34be9488cb49a4f15942b1853f081a31e2642cc6b18fa19bc63f4677819a15942b085630cee342c6428c5118ee11f423f8cb327da2592685c5650ac6314c63c847d08fe32e49f68966990b03342ce85650ac615046428d0b079631aa685c0cd0cee03f466a859d0a1e15bc2a08c851a1618a494894e09a17157c2b1847103ba02b43bb86d719ae11fc67ac96d0cde25aa66bc47f12b133561f783e11b9132162b18c4518b219bc9488c568cef03342b085630cee314c66b8c508cef03341e385650ac632142878cd519ae31e4231867719ea33f623e8cb899eb03f42af84fb2b724f9a33bc3ef0ec633d46b8867699af144428780cd07de157c2b8856f19ae11942318cf528b235c433b81de99eb157c2de85c519d61dda66bc55f07ae55142de8cea99ab163c20a83d6990b03342b285610ac631dc658846308fa11fc4b28c850b1e35c4af0919d2afd32162b185610aca31dc65891a5083e55fc00a8d71027e16442de84a319a9033627a80cd190a33d466b8071084216742b08c9d07e212fc2568d0b099e33f2685c1d108e218a41f780fd1a1533d6066859d0ac215c467a83f1193a12fc2568cfd9ba233f2690c76d08c6139a67ac0fd07de03342b285610ae232040e484cf08e21d7c3b386290b3a327425f8cf49a170f84a7c8dc899eb072c2af84f7027652fc6ab4cd7819a15942b08cd709ea320266bccd7099e33d40ee877508e133d60668cd709a6133c1e3859d0ac2157c0ef806d09ea327425f855f07c20fc46a18cf501ca270266bc0cd190a16742b0855f1a16469420c8d27095a311c21d8cd707c236ac6904d278abe33946d583e11b7d342e68580cd190a0f1c1f780fd0b3a15942b0855f089634bc2568e0919ca349c27a8c811b9a10446d584e7222200acaaf8cfd017a25ba6d5c4d708ca077a697c5611a2713d464e4d0b8b3a16a40668c851a16108c2258d2f095a122c420882122a20f340128d129a5f32140668cd50b3a03f42b08d4d097e327427983e1251636fa685c561234a107c0368d0b1a9a349c25f843b188d342e2d484ad091621044108d0b087600941e64d0b8abe335c0ef84d707c2348266ac3ef0b3a38246ab84ad091621044109151084610ec8d28d2e819b13d40664c4387e2341a33bc3f119a9033662184170b3a03f41f78c850a1e142406684bf095a353470483c71b9a33942af91f119ca157c89d802b07e233f2066c59d01fa0fbc6428dab189210e46768e2b01fa32142ce83ef1b56312421c85091c1a03f41e38c851b9a16741f78dab189210ec21c8c43091621143de8d33019a15740b981a1033a36cc6ad80270566453a066cc49087610e4699848b107a222432785a90a12157c38b910d0cee1adc1f88c011a1604840664c438b3a03f41f78c851b5642dc6219601887257fe21d8d329b57143c28483c70aca157c29f8545081a31bc64584bf095a19bc33a8e091c1a33946a68c891716373438d86e91b5646f416186670b3557ee8de859aa2770f1c6e6911109ce16f4231913b0bbd37362dd86ab0b3532166428413082a37342ce84391887159461e854109e630e4620cc430cde31026e6c3ef1c560f841f88dcd287e342a642c59d190a57ec1f78e2b0b3a57fc2b08c5b193a155421d84bf1a6606746ad55fb8b3a32142fa85f90b1e5804afd4c858aca15842078c8109e6152c6368c83990619bc64256018c720fbc07e859d0ac2157cb00856f09e6177c675877708721344afe8c46ac03158462d8607165957ee2b285612bf63204207843918b557eeafd95ff89e63f72afdc5f50bf20fbc2ce85610abe33acafd856f0c961ddc64f84d12bfb12b470455fb8bea15942b08cc51902192c3c4840f0aa557862b0856319625784659537b899e14249bd8595093557e612c8a4eabef00c4049453b90be14eaafacdb908d611c403480b5003157ce314846e8b430ac42d055f187ae508c68084cf19f957be2b2856318f2376431495ed8f1e192aaf5c78f0d4e1bc2af4c7950c9545d61269174abc315bc32540fd81fa1672940c563188938ce267849a880f15942b084069c5f))))) (q (q (q (ReplayFast.packedGroup 6 0x147c9788471090612741e98c9f0bbe349a666c0cd0b3a15840e48101227e1e543c588d5015a25d628f8483193e332c3378ccc91ab15942b08c8318d9147e4ad89730cde25d224cc0cd01fa16742b285610ac632c4640851f07aa0f4c26c88d51ade077405680b112de120c6628499001a12842b0855f1a9a19743c78cc6893315842b18cb10792157c00c84990b3632744488cc90cde331c88c95ea9adf15846b78c5b079632726b7c5650ac2320446a91310ac632c428f84d907a60f2406683ef01fa16742af840f0b36198464e8d270bc63534663878f0eee576454c83ab16922f6c1078b5c9a9b158464e855f0cde13c46648ce70f121972693c4b51c2d23562b085631962147c26c8565190203341f780fd0ebe18a464e94f90ac21bc470b84f1198d147e2b085651902158c65883c9019a147c238876d1e79147e2b085651902158c65880cd01fa075c056931709ca25bc3b686ab08fe11ac2cd840f18b5125e207859a819b15942b08563019a125c28f8cb1190244dc46a84cf08d654bc314827a91ab033424b85650ac2147c64085631962236c46a80fd0b3a157c5bd84d507aa0f4c6b7913103ba02b4058896f090633146a68d27235a37326a6cd73095a12fc6a64d738ac2236c96f4d6f8a3e125c2b080cd0ac632c42b28c8116f60f5426b88db0eea18a4662847d0906316c4b781ef1bb635bc5099335005a359a6b7c561092e147c2b18cb10aca32043148cc5090625bc46a859d02e6349c0078ba30ce613dc6634d278ac2284c66485570a6a46125bdc46b08da1db4333c1d709cd167e0e885208a3f4f9c24b80cd01fa158c28f859f0792199c5bd91d119792dee9f380cd092e147c2cf8667079203f45bd892d0a8a47446854b7b819a4f9c24b851f0b3e199c3148563099e32e423e8c530a8a1132333c563226211ac0e880ad099e259c65e847f1e72314a2cfc51f27ce125c06680fd0b3e34b41e28dc9019a1d9c29093e127ce125c28f859f1a5a11a43ba83d509ae13541e2851b25f22dec23e84830cce15146b7897a8ccf18a43b3852311aa125c07e8751037606d42ae89ef17d638746dc800f0cce2e0414191e106c246243df4b7b819a4f9c31484970a3e146c66885452ad9167e28d8563197a1c1c2a2852118a6074423e91310c5232e228fd3e711aa125c06680fd0b3a06d42b186750b3e4be428f88d909f62e745fc832b16f61db43b386310c5236e49f085211972199c50681cf03a2120c141846d12ce49bc6b880f324a12dee898846b03a202d429083dd0eca1d6c2de86f28a3f03342cf80fd27ce34b41e28dc901fa125c46a93e70b3a19bc1f780cd0a3e167c696876727c2349c38b855d0a4211a43ba83d509ae120c5bd8d6f82d205b40e283c5003202345cc91be9a4f18a427b8cce96f713dc4bc459f8b3a03f41f780cd092e23549f3851f0cea1c5c1e4859f099e12546dc846a8b3f158c5ce859f0c8b11aca97862912ce120c65c459f8ac613ec24f925f17aa0cac967859f0b7a36346cf82e51ae5167e27d832b0ac614342af8d772b320f74aa080090022011c2ae9131177a1dd465c859f090607bc4b3451f8cea06d42b186451a4e146c1e4892d099e4b3c2de84fb173a2fe46bb95990e161b5c19595b12a82147c9208bd5141a03cc29a926f1b3a0b946b7492d88d611b43b3892c8a37146428d876716f54f9e2b284970ac631e42ce88d527ce322c33784f719114be60b792f8a7cf125c2ce83ef019a23549f38545187b15941e58c3ca7cf15945e3856318f213a43aa81b50c8a13dc6448673171644ac60894eb28c24a0618c8a80a017158464e48d5892e158464e84970aca31bc07e80cd2016235423583c51b91235631487670eda03f40668497201623546528db908fa120c24a8c4912ba52dc2908667015a0f540e2816d290e023422851d1892a36e2805c4971b6b158c64a4497a522125a642c5650ac632126a1c78b201525962128dde8cef25642408c96892f13d4066859d0aca158c33b856f12ca14fc2a08c771a8631ac66b849708dd350e6da859d0cde350a6dac5650ac631f424b847f08de25aa6a1c59d0aca158c63f847f092e11bc67a4c7798ae31643378c4492cb15842b18cb512ca31442a58c930cde32da4b2c5630ac2159463b847d08fe32ccaf989648cef13d42b085631a8619dc628847d08fe32cc9b589649a8703346a18b851b69350e27a859d0aca158c63585650ac631f43378d4318fd320e2b285611905402e2a09539201537262359131099e0f4c0e8870b0a4134b6a5b846a9a07256c2418c9e99d325042418c4a8e171c2c387859a892f0fbc07e855f0ece1dd431494bf087238aa209c629226103366e484f501fa0f1c6e48413250203342ce93fb27ce15942098c3d0ac2316c20b8dc9019a0f1c07e859d0abe133c24b8515092a31246dc84bf097211c46a98ce91a5a072405691d11382340a9fdc565187a158462d93e7099e125c24a8c492bea12fc25c802f1aa54f9e62484ad09723812940c437019a44ea6e4c413019a158c6e491a798a6453e21b913b8872389a6e4c413019a3724940856308fa44ec8ee8cd6a277158c3ca8c969b93372420980cd078e0fbc2ce85610abe158c693913b229e314462b84150f221b5c2be91dd0396250c2418c550c5257543858776a29f158c0f992910afa) (ReplayFast.packedGroup 6 0xb540a54cbf89ee1252647c0cd08da11c44fe86e319a932164b28121190a11b465f8470990b25946428707092a0f1426784d507aa323c23184390a4205b40b48c830031323e6619130990b259424a80cd084a323c3698c851987157c21b8c8d0eee143c89d4c85882e0f1c21b84391909323e21289650242323c65fcd210a12453a648c4f50929323e63a8c8d887233b2642ce270a1234848888c839c1a12bc21d8d5b005e34ca63ac0cd0abe57144b8c5af0d1925964b28971226211b431680cd0b5e29ba4b8c3c712ca12540668971099e11c46dc8c418b5633524b8c49509ea25c260ac5ab0d19304e31883d308e127f6066862908c654ac66a4971892a13dc27480cd0cd215840da8cc712e20e941d48c2d17b60fbc187954c92e303344b285610242348423883d3092a13541e3855f0eee17e42cd85ab0c96331423e84830ba6316c4b78e09082207bc1f884af223e341c6ab80e126a9259624a8965019a25c432c865b0ac2157c27a81211a4257141d48b4919be336c5ed82e5028233824b8c0cd0cb2157c0908d212b8a25ae2578ce492cb12548988629019a162c8ab83ef1063033432c865b0c9a2594418483f819a196432d864d08fa0fbc418c5610ac6377c6c68e0901ba124c41f88311c5d125606684950eda25ac32c920292d71db4a6b80cd0b5e36e224ac495019a157c8988471117e0f4c2ce80cd078e15842af859b0bf2103c4b5931f227e25c40e5864b229217924b5c5610796316a45fd5c50cb225aa24ac4950d5611c41e99131082a0f1c066855f117e166c07e896b8caa076427148bf878e4e7a355c0cd0b3b16ac4ba44a79c3612942598e0d0a12389a24ac499019a125432c876d29ae36e224cc5af0199109621c84251bc512563b68d6f1999121645f867701fa1db46dc849509c503f6385877722621aac64140cd890a03349118485019a575c0668499090a03f43c5879523860fbc3ab8565036a14fc2a1859d181a31d463889f71872180c253459d8932121429f80fd0f161e543c8859d0aca31044fe896b0c06181c58a496b8aca167424287910f1603f43ca89fd019a470c1f7896b182a32445418757036a0c64959496b8aca167424287910f1603f424c853f18821e544fe8543019a470c1f7896a93fb323c3378c8c92d71d5c2b281b50cde180c60989fd094f0dd4ab040fd81fa033424c84a70eba535c33b84850f2a1e446b946778b220f4c67344a7890a1264066859d0aca158c33b8c850ebe1e443ca878b18fa330c65f8db718ae1204301896b03ee11bc2bc85091c1a129c70d4c85819a488c2424677890a1264066859d0aca158c33b8c850cde33d42bb913f0a82072463f8d4d226133d62ce8c850cde19dc2428499019a15942b187950f1631fc6db8c5919ea35342374c858aca158c6358499090a36dc0668563188a488c3ca8c7788fa325a33bc6b7090a1264066859d0ac61d7c2bb931f0a7e150463b8c850c5219dc67ac6b70cde33d42408cc09b8705a400c4d4d896a12b425c8e010a123852322c32b02a112160668c5d230a1594322856318f203342ce848529b21a9c644856518de13c42568e00890b12141f683f12be1339e6dc846b08e210540eb93170b351916066864518bb0fb41f08dc28c8b0fb462e864507a6353426c84990792033407e855f19ce342c2f185e50f1e1c2c3bb4d0b8c5253e2322c499019a342c206864518ba16f470b46458ac619126a6c4991a9a37342068d0b9a163cf48c2c5bd18b93cf60668e179ae234061f683f11a0137362b18d4d09320fbc07e859d1b9a14840e891310c523254a7c95fc9b9b12642b18d4d11b20fbc07e859d0ece1c2c23585bd2bfa32526d8c1cf03ae36c42904d4d893203346668d4d0eda35be3b3846326c6138a6a6c121019a33341e983c5093203f427187650d5623548988c83882a166a46ac1d108ca148224cc0cd01fa15942b08563093223546588c81199a0f4c6418d4d1b9a138c056875d0d4e25bc2418d6e9907235406684991905373646a8561019a12642b18cb10aca320466683d311b603f48988d4d09c61d7435586a70b36103c62d847d1adf33142f2864a9a9b15842b181211961333627084df03ae1db42384c838ac2158c658876d240531b60f491be91ab15842b188d51a5e158c2b08d6f11aa32dc6a6859c91ab35bc24c80cd07de03f42ce88d5199a31b464183d32bfa177c6cec1f30afd31b608086a729e5235663680cd0932138c0e3913f0f2a040426f8d6f01fa167446a83d31ae7177c62e4c6d819a15942b0875d0eda44fc0e48d73226231b26b9c0cd09321d7489f81c709c20f142bb91ff0d5e1a9c3558d6f01fa35cc2ce4c5f98be11fc4b94d7391aa125c2ad4d6f819a349a6a6c66f1925349e3c59222999b07cc080913f0eba1d7c3c584e52b5e235262ec0cd12eb0fbc693451f86ea01ec99f44998ac2147c2ce80cd093233346a68975244525c662e897108fa251262ec47f090631726a6c55f263e07dc3af87630f221e2c2bc92f111aa156c24e84a108de11c42ca84db2206077a28fc499199a03341f780fd0abe147c98f936703ee1d8c3c892f1094216442ef8d2787da385a28fc499019a16742b0851f0aee25d63c887950f1625d228fc499019a488c24c854b199a03341f780fd0b3a15842af875f0ec61e442b9879511aa)) (q (ReplayFast.packedGroup 6 0x2d2466f8c2317a60b944304b5b8ac205a42b18c51019a06b435b89670d1a195432b85950abe2d6c3148c8d0eed2d6e2b08563196631443018425234a57fa4b3c169019a16ac2c389711ae2335246cc375240a22ac44b85d30d891ff695d81c086c315842b18a0b1b6e27b20e0c1690ac2158c65881c1229e310a0e0c1690ac6070465e88d90ac232c406686690ea2157c0dd81b50ffa16ac8cf8cb91522314c2ae93e3084a32342408603082e14244b38c83015a0d82548c523081a151c2288a0d00ea22e41aa836917f205bc97c849f199922e65a192048ffb148c0d686b7019a070434881690ac632f42b08cb10cd21d4434686570cb22f14629840d2572151c29092f916b628340e88bf9177a0da465c9205115622947fb87fd236a2f5445c8a90978b03340e081ad0d6e1a34211855d27c615842b181691962033432c865727c2105c0e08cbd11b206b435b855f191a31d4314846719721204301896719060d860f4912e838305a40e08bc506c2158c2b08cb10a8a10946294361819a16bc2b0856302d232c406681ad0d6e07045e285110a8a314c2a48a0d0e0e330c6319285069e2fe46478b9d06c210e46d94c8f8ac2158c65884150e0e236464780cc998715842b181691962105406681c1178a15146298549141a1c1c46c80f5173a323e34195810b3615842b18cb10abe323466191bd0b8a192c2388cb9015a12044b34c638872356a5e2c5610ac632c4383873e838315842b18cb10e0e033439c81c1081a469a0e0d4930cb2146a0d6c169019a19a43a885610abe06ec0da874b0ac6070465888d91bb22f145068c63173a03d4647835525ce32f438395db0cfe1a1439c8ccb29264ccc20a8cdb0359332e38395db0cfe1a1439c91452926074c20a81ad835a1dda647c1c10ac605a45e28a0d18c62e7407a8dd90ac232c4066855f191e338c6a0933319da497c66580e303de04e4878896719e602f468f4ced8ac2158c6588bd52212360c1428bf919d705bc666c713069d332e354925f023e196c6d0816f25f2463423381de997f0cb46484c8f86f60db465e8c250cfe1a148fa8c9098c707042b18169178a28346ec80cd0d0e0cac65e853518c6323c1ba8c25192307c41e14c8f82d207046ec8563178a28340668687197a14d463188d90d021a246dc832b0ac232c433487510e961c946d788b10aba20642069131039202b41e189672a663092631c563019a1a1c65e86690ea206ec3a583550e4a22bc45288b10f8a200440c92d1184a0dfc5928bf92b864c644b3826f16b52f160e081690ac637642b08cb1019a19a43a881b50e96079c6488cbd18c656d46128bc518bf317c642c8b110320ed2631c1c102d2158c0668561196237640f38c91197a05945ce8c63191e32fc34a8c8506de30941968d60997f158c32d865724be0d3c5ea8bf906c60a146c14c8f82d207042b180cd0ac232c46ec81e71922318c65e8355190a1a5432b8563038205a46ec80cd0abe158465888d903ce324465e8c6306aa321434a865b24be2f545ce930727c2314c20a81ad08fa32e431495c5231a552c66f4c85819a158c2d58c8f2bde32e464284af1c19318e0f385610ac632c40b28dd9019a157c32c849f244e1a5492f80e90b1216acaf78cb918c61c4c1a992cd016e49aa648c1650d0a1a1c8868549266647b40d24c8f819a158c2d595ef197232146ad8db32666067c70684a91c4d32162b186051649318e2b18bf9173a2f5414d82851b1a18ec6c84c5f8e4a148c2988c4398a610342264bc58ac632f41b98b24838305a42b181c11b6e4a441e58c5692e71c1c2a08777039615f21eac5bd1ae107060b485610ac634ba0b4c0cd0ac2157c0b481c903ae077405683d503822f1489f84f30afa25cc62f84830a96332c31495c504ae1a325e2c0cd0ac2157c4b78cc70906331431495c516ba1b8c3254b5d8d4e138c250800d0c5251cc68041c18ac20f540b480ad178a25bc06684f10906331431481c104af16ac32541c183ba157c0668561015a25bc2418cc50c52571405b8b5d0d6e19a43ab8755036a07043a5868d0d26192c2e686c51126227c8da88192256095c616820d07420c141878bb717b52f160b481c92aa525c61f78c4287ab05a40e4955307a925ae1d08469a7861b1a1eac3d502d211a424a896508d610541e386af03ba157c06695c5019a31042cd49658eca136446a4495815a07740eb855f0eee12541e283d3019a1c2c2d5864b1c391256273851308d511a60b481dd0abe03341ea95c503ae07442068f3908d213dc353877709c6142c226446992e203321eac16903ae1db423484e509ee1db40b481d708d2139c066865903a20f5479c8c410d190f563b6816903ae11a427280ad09ea18a470e4169990a32444b28495019a323c1e284cf09aa0f540b49131081a105c4b586e30abe0fbc7048ceb09521ddc2878e2292d746345f580cd09d2318c5e28691180e05940f392df223e25ac66d4c0798ca27bc2ae853506d238146d784af05ba354a5e2d18d17d6157c0da8707221a1ddc4f783a50752301c5e283ef291105a624a89651922321464783d509ae133c1e280cd0ece1dd4314846327c2146c97c8cbf2a5605a44f7855d17d6387439c8b99001e56341b08b8082d31d9c231852102d205b40e2851b078a15143488019021a33340148450999b) (q (ReplayFast.packedGroup 6 0x1b241fc86c6892b1d6c4498895113e1fec44688190e460b9e9b7835506ea0d745d18a1317fa43e4a72828305ce2f6a242c3c70ac603f43ca8561090a32cc3cc8c23092e033424a85ab1c561754547448589ea121224bc0cd0cd21d540da874b0c7625aa24ac0fd0f160f1c35b82570d1a0332242c0fd0f160f1c35b83b584ae0ed406643c784ae03f42428495078d121607e848504ae1d7c066856111b6331c36f878f198a1aac23e848318b625bc0568c13092e44c224ac305090a124e3ae84f5024207cca48814e878f03f42428257019a0f1c27a92910f160ed2242c5610ac632c43c88cb4878f03f43b1875f0eb603342b0855f198e1b7c8a486e11b3e0fe46cd43b58d561a3212bc0fd019a19a432d8257076a1e443c58799078e13a427a875d0eaa15840da874b0ac632dc6118cb5090a4f4c2b185610926308a1e3c0fd076a1e643c5879104ae033432d875d0cd21d442b081b50e96158c1e38cb7184632d4aeb8523090a1204249c305061e4bd45e944858ac2158c1aa837506ba282c87c8bf689031c9498783b2878f03f406686590eba480a1dac257019a196407e875d0ac2158c658920304ae158407e80cd0eaa06d436f83c70dbe1e243cb83b518590f1e2b08cc7019a19642c58591198a177c2e989711c1204fc64e84af1aad0ed66648cc709d232743488ff717b62c8c1878a13002e3e6444f8bfd10320d741d94257876a095c8a743b5876a03f43ad875f019a19641e2840d04ae4d74893851d039e07443b1875d0ac6314c6248beb09c61b7c1e387890793301c34843c78b32162c2c885df1c3a2e644b843b581fa1d6c3af80cd0cb20f142068257224e14740e287910f161e642bc869109d2453c27a87550ac6311462c8c5713da30145918ff71785095e07e80cd0e661d6c3af8659078a10343a881b50e96158c12b83b518a6157467e8cbd192a19a41e343b581fa15bc1da43c78f1e1e5c3488c251f3256f462f43c588d6235489843b584ae03f406687330a461d7c0dd874b0ac61e543cc8db70a860f142358471015a0f1c1da8c2718aa283c28f8968876b03343348751036a1d2c2b183c913da30141ba83b5261e48121e4c5630902180c2538958878f25b4660848118b10f1607e80cd0ae6095c32c85910ec61d7c3ad855f11aa44c4288958503bd095e07e80cd0cb21d7c3ad875d0abe070446a91310a22103490181698e661d8c2b781690ab90706333847082d3079c6d540fd819a05a407e81c1078a162c32b86590caa095c5bd900b1b62235427191310c5232948ab88310bae2a1a12bc0fd02d2158464e80cd078a196412b81c101fa05a41e381211a410f1e32a865b0abe571445f918d07522d249c88cdd19be2fc45e5833305ca338c8f58ce0878b070407e8485078a0f1c1e48db91b921054206859b0d5e125460943c981fa05a40668257090a16ac8cf8ca50792103423e8c488793033429186690ea206ec0da84251892151c2a28451140632a403a88b906fa2c6a1e3c6ab038212141e2855f09250f161e483c7078a34b2249cdb90cee339c385859b082a44c40ee89650eed121607e81692015095e07e81690ac232740e080fd019a095c28d892d0cb2136426784852262113424a4485819a18b42ce8a6e84af103407e8169229e31220e0c0fd02d236d207ec0fd02d215842b18c931b6e311463b80fd02d203342b1862904ae07044ac931f27da467c143c6e3251507062b1816901fa15846498db7188a02ec66b40fd89ea44fc0e48c13039607040b480cd0abe11fc24182871b6e233462589750c5216ac07e4287a576070489f847f038e02ec0b480cd0ac2157c6818c470c52152c45f825716ba1a320e0c169019a15842af84f5227e4c7c0e381c90396256c2ce8484835b150495d416983824aec0d6862903820a1c0b485610ac615042a58cb308fa31420d6c287038206b40b480cd0ac2158c24983050ffa150439c91df0c7b308c18c8a8e8927259c14381ad0d6e03342af8493074a5714895869289270a1c0e08169019a15842af85630926308c46585411a8625cc20a857d0caa166c0e485c508e1124e3aa81ad0e96033433481c109261b2444f8819036a0e82249c4e924450a1e0e081ad0d6e05a406685610abe158c34889670d1a195c32a8287196e4ac450884930eee46341d283a917f630ac5ec835b061e2362249c563050e05a40e08561196e36dc3148dd0850f03340d686b712ce1a3432a8657038205a42b1863d25620a1c1b08531092618a423e8a0e89274ac43aa855f0e96158c3bb918d074a0ea40e589d513c2272c89f94c5061e13a44558897002d0a1e06681ad0d6e259c34686550cb2195c3268d950d220a8c2b0855f0ac620fc3bb8b4919ca337c06e8493108a1fd4143828905ca0da446ccce105a2338a41fc1c12446070431489670a6a03340d686b70d1a1a440b486690eaa1d440dd81b50e96158c274883f1fee27f459188d9064e477c1aa8725115e1f1421d818096470c3c43049fd88fa2f5a46cc47d184d20fe0e0863d1b6e18a40b4856318aa1dd406681ad0d6e259c34686570abe52fc4fe883e8c7b03340d686b712ce1a346ca81c102d219a43aa87510ac2157c3a5856316b6108c95b83610a6a07cc89f84e9178a57143148cb311b2308c5478b230baa181431e4bc58eaa15842b183a50752) (ReplayFast.packedGroup 6 0xeac057807103bd25ce2d782df0d2925c68e986f689e713cc7b384f308723d523a4c899004a1d224b7c96f12e625c416a9071096e3e6a4b9c4b5097e3f524b8cfe3096e439a4b7c2d305be41c425a907892db0ccc9e3823692d718a4a984969815a104a4b3c1210d4e13dc27149658b7e24b24a8c31116bd24b608f860e91b71424aa348d983e2543a469c71106a520161b18285232620145d748cf8b5a471a466c5f90a1e107a465c0730bfa090245fc65d0941177e2c8858b0bbd22e628793309143196428484a0912b0a8c5c648818d5256c2429c4ed0d9921160f2837100f251fa41fd35b0516497a418c69d09de52b240ac2490c22444c8fd47fd8f2632fa3fbc48323a91fd68be91608eaf16242ca86948eab2db45be835915951d4606b84a08e9712e4a0b4721804e4eca364c56b26511aae99382a08cef193c06d938c8ccf097c10d446f83ee01a4237875f0eea18c4a42931e836707a40d340c78056579a060c0c10366031a32bc7811026205444b88810e421b3232ac1cf069d194e3bf815b0a5e4cfa31ec523268d180e2c385910d2917c610c82170b1e503a2ced09b0496405a0e0c3630381166611e806b2a39163619186a90df115d6285849a8ae741bc7cb455fa966292a28fd5cf296a52ea28dd5472619037606e865289e710ec22290d089b71db4acb830089b319bc5df43d388720f4a253c4a716120d7456f44a786e60d645f644998b4e168c2d490ee887f563c53d85d314f110d685c843f216a10d47a844978c0e18246564495a5d22ce43048cd289273e945278bb689231aa417f4485a66a068a21bc77503ba1d8c0e583ab074a09e4325919d2b5209da212d19d2b510fe6011817501050f4e454843b086e3d8a1e4c6e3254d0f1e01591c90316454a1e2c11f07521ddc45d8303063a0d1c6f043b58bde18421b0c03322310b9e2b68df30be20f841f884031b8e50fc68242cb81b612c43278490856b0ad47c984ad1f110ad625f84af208d070618582850dfe19c40e087f7056907063fd8801217506fe52780b726d906d629388a081fb214c42440cd8aca033407e8561037e07042b195e4819b07040df84f5038206d429f81bf01fa033494893470ac615946078c6b09d21d5463e81f326a607b42be869118fe27e43ae837510c22c8c29a8305179236bc08f944c850f16f41eb41b5836a07040df84f501fa30a20dac1bf038203f406681b509e61b8c66a940512e106d60e081bf0a86150427a80cd0ac61d2c0da85650ea203f40e089f9187611f423f82cb18f62544346828704ea303a165c58901fa1094a1d9600850f31fc63586690a6a0dd4948869118fa3fdc240830f179105b60b68dc284af00a470f41c1838206fc24c80cd050e158c2b280fd18f207040df84d7099e12644698561190203344b894230b22095c3b183610dbe254c630868d17321514981425781fa07042b2897128461644acf8c6f0ac631e40df84d5099e12642b08c81019a157c12b868d0e0e30f42a2877703a6451212bc0fd0aca06fc2b184f718f1070662e80fd0aca12642b18c79019a070427b8c890d1a1a4c8958c11250206d43a593bd07f107062b2856318f2196432a9338837f03f46808975287e31720ddc1e7029905a65a1872481fb12640b480fd0eba0704a6b82e7037e095c3af867703760b2c2cd8415226202b470e42cb81fa095c1b080cc837703f40e082e7037e095c3af875b019a2eac20693070e6611ac89883c50d1a1a541b084db03a2072405687930dc20b2c0dd8cd1090625ea165cca5090625720ddc2e701fa0ed43ad80cd0cd21d440dd81b50e960f1c07982cb05ba4b9c1a7907a878f05a40a743b5942a120c47443618f1e1e2434641c185ce158c07e80cd0e9606d40dd8751037e05a40e08c53229e1ccc65e8425192a0d8425341c18eb619a45d5840d260e148c3998451141a32f403a8a9119721e5caba8c2482d30b9c0df825701fa1d7c3ad80cd0eaa158c27486df02d22eac20693070e661a442359131078a1a340e481d70162133c9be8587192a283465d8cbd244e35dc006858d25c20c144308c2482d3033407e86df05ce095c3af856302d2314c0e084cf08e202b41da868d0f1238721dac56305ce05a462981c1099e310406641c185ce05a406680fd0eba1d6c3af8257037e1b7c2b18c531892233c3b183c503821054090846507a6166c2d58971028a2e6488f8e1d02ca05bc3c483c917d50d863048b2482d3033407e86df05ce06fc2af914f0e664f8c212850909f61d7c3ae816903810b9e07e82e70ade453c0df80fd05ce15bc5c284170aea1e2c3ca879104ae1d8c3ad80cd09ea1a342d58db70ac6315c62a8c45076a0d840b291272666489c9d281a5001a02b404b43b58ac6316429a85d31c450b9e07e878b0f220ed20dfc0fd05ce1e640df83c704ae15842b1863d060a124a173c561078e06fc1738c2d06322a62173c56101fa0f1c35b8257019a1e343cb8cc90d1a331426c85ab0ba638aa0dfc485078e03f42b08495037e33243c68789185a125c66241bf892a0f1c1fc889f1032224c3fd848501fa1d6c2b081b5037e136461682e70765136607e85610f2e33143028b2c892b0f1c1fc889b1102121407e80cd0cd21d5c3a88561036a06fc3a584952ab6331224ac7890f2e332424a8c2c87f3033433487550e96)))) (q (q (ReplayFast.packedGroup 6 0x2e5460d82d718fd34be5c085670ad215b429390f4997b35742134b818ace15ac2b48cbd1992121c654443d8a461da43b0873e884f159c2138dd71702148c0ea843d1a5e363a6ebc523054637ec6eb8d8e9bf7148c3b487610e7610f26f2d1c50b5a2daa6ebc1cd03aa474ca1381a49a6b450c5b5443d884e159c2b48c5b18ca149c624443180124eb2213cd35084e10f42188dd6884f37942138dfa9a6b15a42b691b90882110c69a4d8f8ace15a46c78a0313de14945094d8f8ace15a46c7852d189142e61d385670f161c2428150b586020c0c18e829e8ceb19d429a8724a13715048ee4c7d915e20ac455884b18f93536350949c97d70c6c5f5951305fe1d6c6a650718f263534248506b8d0e1e1c8c1506180de050cace468988f63292340c6890d02166a82fc6510b4a1c6c2f7867d1112448c3f7896ca0b30ac433b504781b612bc247501d8b5212e422087190f3a47e280bc16f0e26500c1a788cb23164be2805c3dd1bed402638394669fb31a9c37a4061876a445403047e984621fa498c4fab9b9605327a0c54702ca3d027cfc5ab0d2938960258e24835f14bc0d74f9780f24bb27c9ce0d03493d463ad8767198e192a7a0c1e924393cf60f3924103453ce691985bf16d53b0e05a80188f970d4c0ef82650f952f6637f8bd89d7f079c0e781a31c5f02140458dca9c57293c89b936c9c4f3b8c1f890c89c471c1c39e47ed8fda227a70fc0652a29386e9ae943b25f1385e3fa936d176d38563b6875f0de51cae081872a8a071704a7a40fdaaba03f42814a6fa4c229ba4bad26112e9031e93080c684af498412b470ba4c21c2a0b6d26102d9121693084849c1b498499a4e09a4c24b92702d2612b71380693094709bfb498497e4df9a4c2576a6fad2612ba937ce93095889be349847cf4633a4c218ca6f6d26129ed36e69308db8973349845cc4de9a4c24d526f1d26126ad37869309358851b49841464ddfa4c24b7a6ecd261232d3756930920e938349844e04dd1a4c249226e6d2612395048e93081229b9749848874dc9a4c2444200cd2610031166e930859a9b8f174c9b44dc385624ec2431c53f10c536ee0078d2c9aef35dc22847f183a61fc2681c77f1a0534061ba8d0090631e0441848ad814622b26dac25d1b0d0a560b382948aeb19842ba474b8b521d2a46cc32111b136ce08e95dc9ad71a8c6b54d49819a352267cc0cd19f136c60668df49b5f03346f84d25819a34926d5c0cd1bf1369e0668dd49b3f03346f44d9b819a37f26cac0cd1b7536460668dec9b1b49849314d878bee45ba6c1c77f298914b6299852c8bd3078c2f44d7d8f0653426bbc4571ae7151c2104b5f83e62d7a6b7c0cd1af9356e0668d869aaf03346d34d53823e0c0a6a6c1c707852f660ac8bd89a87094c8b54d4183e248a2699c5d50c8534be1c88bc49a5b1e243254cb583ca1e1465a4d2183ca55ba68fc3190baa32e2683d1c30501341629f84209a070d74a9941b58d4206d2680c52f188533f63be86050e4533d619683270d211cae93081ef02124b7c9ac808501a91ca639587450e5133ce18d95ac99db498497291f097d71d943ae837f17d60d3a14ac29506a5339e93092c901164cd2672d261019e417a671c6352a4d338626792ce99bf0d3c1a585fb19dd337630d8cb899b71b4c36f877699af067403492ee98474b3c5ad88ba8b971a942e54c0f9f96303c6114cd58efe50541d84cd39d860fd41f683e31d7d333604a92ef00524d82665c2251ee1331e930870d0e225752662c5290a6a3322661cf35210a05dc7d1493b83c6078449d4cbf816e32fa660c0b7065a32fe056827699731e149524cb787ce0f9475c4cb59b9655ba659c32d050132c674e83e51d5132761f383f720b120fe27c883e98f71a8463d4c8f8f0e5592646c3f7203532263c9878f04f9130624384c0990f0e740ad93ce99071aa41804c7f8702358263ec4870997132c0db927e836b31ec07e81b498ef31dc7a74c7b890e527263bc4ad1eb131d63cb95ac97670e145d94c6386d2495a62fc34b069a07143ad83c28ca70dd43294c5d83ce068c62cc1cf029d315e1e8900898ab4cf4a994c5183c6056c0bf4c438dfa1dfc3924c4180f24cfa61ec27300b51fc60ea877685130ccc14487f123f530ee0b1834a985752e41f083ef215130a697c855a8c1b17b4216860c8cab0a2c17e82fb0eca1952613c7650eb61bd2612c3ad0501308e7ec84af21b1304e3b2873c98230f9c7a04c0f89d2321a603d01d095e3df2602c781014611ec30d85d525112fee1c787fc97f30c9c8ef4bf787061ff25f5c1c507852f6e0f5838f24512f6607a867525cd2f5e0f994ce97ab435c25690e297a71b8c9a74bc98c5211aa3a1c0b70e852f160f3810b034d2f0e37e87e10ef619bc42894e2977f198424d4baf83d60e2c0d348c9864a23225d5c1e725992e360f394c6917f14d44f745138eee144c45f4b859f3612bc8354b7ba8b60d0c8f24b6d9ae22d7e27a857e96bb0c045adc5c50d6635c25a1d15303492a6686584bf1f812a4627a91c2951f3f2425790c494df01648304a1180e21082507c5c50d4e35c2506c6292b3d04060fb81009417548ca6049fd8f0e1be24fcc5090aad278632c84a093ab01ac03685fe93971db43af86f892eb19fc342859a8b1b1e4c2c6485990b212dc25a8faa815f) (ReplayFast.packedGroup 6 0x564479851458c263d32647d1450eca323a8a7c065012545262c3821ca28f0194a6951458d0e44fe3c3873ca27b0874706812303bd44ee0e881c9034d44be3b2875b0de5449e0cc818f03bd445637d918d0aa54446888837306e22822888cc2106fa277a70dc0670bfa485470d8420a21f50741b88373132d41fe83f83f71d5d44360f3911ea1e741f41f38eb0a1c738143b050c9a44243240e650d79a32166a864c1632a21135e26b83d88287050c0998d1aa177050c851c13303bd422e09a814503bd418668d8096a08f38340ef4fd181a203240ef416982b61bf40b44fcd83d2058c0d24e259c4a24427ccc07103bd389623c8b0e9c271a7c6e94e0f979e1792705cb6b0539380645d88810b761792668c47719a127ee23b89fa9bff191ca7c4c8b8bf210821e2c8811b8217942dd83c4902b17bc40a471fa0c6414438f906692f7322c23c897a9bf717b42d2864f230245ea6f7c3a7198e15b26f5c32d0f261bd26f3c16b003137961d28797179d37761c986fb073537660b58a8182ce0062351c6f50d460a7247dc8fb08f22a0226ec4dd24a9375e85194b89ba7083c18891469b9f04240818de101a937360f4814d1d7e0684aaf4dc583924bfa6e0c3a9023e077a6dec105021a363205ecebd017a422a6d6c1ef0156077a537c0cb00e629bca14459f882a1c3c2cf84729b530c74aa04beb85160dfc5f5457b8f16152c2bd456b8a6a15aa394c66f0a6a1ca26d2c1f3024252f26ccc37f17f1363e6c6826c9b1709644654049809201140ef4d8981b20ab42134d858c9e411a6bfc2ad283135b665e818703bd357635384f70de935666ac84a909723f426accfcd1fbd352e03781de9a8f1aa4a4d41fd8146186c0fe4a3f83d6058c1c081a2947b2de41c18b688f970c1c51e822f061e28fa01bc0370f9534e601b8e248a0700dc2814d37806e4182676c03719d9336e01b8cda815f00dc0574a0b806e282a5a1c0371685144e01b8512975700dc5d54d35806e44f2697c03727c9166601b85988d5700dc35543c5806e0f121e3c037078d34ae01b95729a5300dc6ee4d23806e52fa68ec0371c01346e01b95228cbb00dc32e4d19806e571268ac0372a8933ce01b90f2999300dc94a4cc5806e576265ec0372391326601b9152990300dc7054bcf806e46f25c0c03723e11bee01b86fa96d700dc99349c1806e4b32467c0371bb122f601b92f0912300dc4e0403f806e00fa135c03704d5209601b88bc8eef00dc448476f806e48ea375c0370dd51d8601b8dcc8cef00dc8a445e9806e464206fc03701bd15b601b877683bf00dc0ef456b8ef6530a2b4c1590dfe05a2262c1e306da56ec2f4440983ce25dc0a744039c0a1bd2172d5ad0409076e89b9276839b00dc71283da806f073420181db27f200da0edc403039a076c1728d15282610220edc1db05cb46745b541db8806073464081db0ede15b468a94111a522dac4678251287e34748e982c71a4634dc17f8d1b251a34641728d59098a102609f8d2a8807009c33b81cd190215ac2b4856d07c20fbc1f68761280a371420184091ba612fc8a88bcf104a36143de940b274237023b0c56d0ad60734a02867707c210e46e7467796d632646a58761039a05242048dff097e16a40138d991902076c3b7924d0d6e19dc6f594251b120bfc5c09385251a0b946b64c998ec204fc0e647618ec237ba3b4c65b22bd1d861f18b6b039a15b4a1f8dbc88bf083c22f47218b22162c2f145a18582450a0eac65105ca506489c85a0839b07540ed81cd02960d845b54567801a4462173c2cd252507560ea8b6a85a30b348f741d5a33a450c16682d50e4207340ea81a305a20b9c3b487610ace15a46a34c958b221a4a640cb6b18f30a8c8a14c6f8012086a224c24b089130b60158110979f036421347df8b7e178a390c8cf16d512ae25581a48cf70ab493444278e424542168c2d116d50b5e18c8bce85a30b5c3ef867b0a461da43b0873f05a2109c16e923e884f1da433d87610a461cfc16882d703b6073463c815285a31f7c2d586e5185a0b4434942d78a46109c16b8457089a01a48b44c2d884e148c61646898d1231ba63cc7df084e148c2d586e30d2630b62ca8457193211323efc67b0a461da43b0873a8cf70b5c616867b0fbd30b62b38569198a30b42938a18985b15a42b38cc5142519ee16b85671406159c2b4867a85af0b5c69a44ff8146186c30291d688131b8c92642d78812076c2b3856b039a0b5c5b584fb065634e216bc4ff059a0b5a5fec4ef19292e06326864f0ca248d46c544ff839a10240ed814e8813102416b443d81aa0a02204c2d91bc90b5e16b840909fe10f46d444ff8ace15ac2b48b25165a121c58d443d887a10245c08523039a07540d387690ace0de41b9836717fa13fc2938d5d172a2fc4a19956697fb1da43b0856703aa15a45d18c2d17fa33ccad68f99057a0d3a204c2d70a4607340ea81a7282237aa16bc43d0a4607340ea81a728221d842b384091b5a320463c8b1b19520de41b9871d172a0b5c60d4c818ec2159c2b48b2d19920de41b9871d174630b416bce1305ae56b263cc5670a4e2cdc65e94331afe092470744098ace15ac2b4856d1a5e32042048c789a5f10f40ea8523084e4d7c2b38d2f08f225726aec56703aa148c0e68b1b034e1d846d2871d06ce0de41b98de717e2)) (q (ReplayFast.packedGroup 6 0x4342876c3cb01f542be5b685fb019e47bc139918323361b040688587009641b2855c031069a50b415d82c7010d41b6ac682492945012e01882d105b2052c6f8804b00d225a265ec02f19793f9606880c91fa2447c7624f27897643b23bac99513060c3c4c34763833641b41cd43df8ec61dd4325404b809604841ef4ea59d4a0fc47f249db8b0e276a5b6c1ef16da557c36092c9236634e406a80a717be446c8e08f270bf609d41ed8e2d0b0e192c3c4820525920b3415d942b0696273cac64bdfa4a22f7c219501b8eba4fba793c273119625a45b691b31e4e1b027f2c3ef1d512db62fd8d3b0b0e1b0401689db8b12010c06580d3284635c48cf896916da04843b1878903be2e64706807113b53c9e0f792c901aa07342c7926c8d8317ec92686c094df08947f246c18d8217ec6fb46c18d8217ec53790af07de4292537c6c10bf60f846eb46c1a15617ec13986c10c9618943ba87670eda4fb413a8d4f231e003c5378e1528d60aec793901b07de3b1a94ac133138142ae94a85fb04e61b04325862501961dd43b68d4f0de23854855946b07c23b1a94ac5fb04e609d49f686c10c961db43b3877514de17ec360864b001e463a360c5fb0d8249360678df6a0db0b0c9264fcd80ae04cc0ef859900de2a026b9c0571bc637641cb46c18bf609cc13a93ed0eba1d6c3b187890f1e29ba173c2cd0d8250241738395001616247e68d73083931be10282030b0e31ba793d3fd27053c5678a82491e4d1a362c385910d19390e210851108ad29be5378e7d019634ec01685870b1246ac83680571bae390c845927d80e205b42104dd7a14a0f948684a6f9bee032c69d85870b1246ac8368a6f1bae0f841f7901b9e86092c80d4dd79bae422c09a8b99142141b68c784511e9a41b416682bb1d0653b4253506d917641b2855c24100de422a82cd2951be5406600f90589feb3fd47fc4e0f9fba42dc0348421011e3c5c804872f0b56383a78bc39b072e0ae493f4f0987ba0f5ca8889e7889625a22fdd19d0bf5276e2ab927c8bf717ec4ed46c99b96006406f814e8bf7279c324864704e6450c9fc9119236600cc32285dd0bb61b5c69a86c90bf608fa721c3ed07c242aa4f3cf0913b7450c88c80090016390a4e7d2e913b6273c1b389e69d8f3c5c7634e43a7f2557c8e08bdf2b9648847214f17849a092478b4ec79e6a092c8084e439d5e40641f883e11d8e09347215019a916092480c4f0984e644640058fdd0481117e2fd856c87ff0ffc22f44d79a72135c0ef4e3b849a092478d8e3b044a3c2278dc24d04923c6a82ac3d707b2403e2c3939a9fe73fcc75d8225212d401e803824d048e403a803d0550496401a646d20f191a092c73e52ff840a080c2c4800b0839498e73c824b1d5525469078e7d049a32da179c2f30752495c19f926285e70ea411f85990bf60bca3e5c7cb045e0c644a852fd85820b3417f52f1a9ce515a977c5bb0d692f7e0f78ded24a1276e1ac837313b5129e2538bdf06ce302a974c37106fa0d945f3473d8f121cf2973c36b06ee0de44f342a7a5ce0a9c1588f86a5cf3f2415290429a8b346c6a252e5a3720bfa96fd1b925e94b361cb951707354ae61f88e62a56701bca2452b18b5a4fe4a038150a5274904a879292884f12fc213528987364a241cb52a780de090a952d2d5003248d414a5295805e054281cc7810d991c4674b83e72071021e04680871be11c361a9870d0e213f7e25b8fdea52716fc6794ded821a37b270fc02f1c3d44e63b6875f0de91b261d3856d0bd21b22713ce2707ea0fb476b5093855e210c84948b5a27222d22ffc7650bfd46268c48598a5173814378528985720d4a942d2670de61aa410f52578bf6495a2ffc5ff23714a060738e0aa4ff1c4ca325277a4523312937cd1b013549a69208352a4c7077c179c2f30ad9498669c83dea4af0d0411f52558cba489a926c353072d492626e846503bd351e3c98d46a48b34e41ee523f8092085a91dc1e9034948d63b2833d06051cde34f8b228e631cc439b5233839236f489952298eca0cf417f4037851600da90ec397001e0e4a907d58707ee55aa902cd3907b147fe0c6808b22f947ee77183f721c947d63c38cc4a293080c1028009229147c618e92f4a3db3ce410e50ed897e43b26acc4bb1ab147ae6ac84bf24891b26386859a8d5f1b24357859a9eb700c4a1b41c192c6248c4b08933038224da77fcf5b1dfd47864ba8e148e231c442cd51dd9e8a0f9c72951d78486465e2c79196a1ab435436190d0a3ab3f841fb8e6a9eb712bc25f8f5aa3a31974783c8bd244d3bfe78384ad1dfd1cde39b856c9f7b10bc7de51cb9e0a10b477d51c9a58250a28e3c33f031a0e5a4fcc55d13f211428e2c50307b546f68de8e6907ce3eba8dec3f707ca39728dcc6b10d5a166a8d6c2430b2a0a828d3c5f90ad9465e2ca86b4a32716246bc4b4383ce2d0a8c8d53b1245462e19f8392a3130cfc0ef51858db61bb42b6518399de46062c4919aa1e7198c38a4eafa1e60fc41f08eaea2fb0eac6e58daca2df07240eb8dbd02951aae35582e09e5338fc1f38f289d3741441f88e9a89bb012c26e516980d602e283ec1e703453a0eacd908707ca41f273ed47b07ee0f947634c8d9d06323473e4e8387ca0f9c741515f9c0a1bca83fc1310276077a65bccb720fd455ea868f5ca2a7) (q (ReplayFast.packedGroup 6 0x3704a3a8eb68097012c0468759114f07bc8f782032abe4c6a3acc04b231d1cde3c78d510dcf385432546a1841a293c94793ed14511a066e080711bd117fea928afb061a2b6a251c3a71bb1012e025808d09464fe402544c5863254d2251c1ef09460b640a544a383de075c21242ed949e2d72025c2ed011a37dc0f782d924a2557c8cd858700950bb617683df026a016402b80cb01a609d40ef8dd91ae6378c90e8d2c85db36ec1764343801e192a176c08d05da18a41a181ef1b6646bca9887b6868718a431394230f6d0bb604682ed03de36cc91291f702a20764aaf8ded0f6e34447f242ed85da09d406980cb06860f7c02c8d73223e1edc3468d708687032c0699367011a00d413a83df1b6601646b986c9223e326400a87b7280a35c44b484170b22128c6078b1a85db0d0c1768e090c8e02349588453886e34d21a1c27505da1e3c32383430dae37bc1cb81e9011a042c9fc8435829638bcaaf4343811a4ac4176c08d02471e3c32586250c4e1a0470a40ad8d6613ea046d5cb015a10d427a814903de048c0468789060a00d413a83430c96467c31382ed1aa235d2176c3930e722b1417683a70aaa05bc8ea4435815a052404695cb0f120bce325919f2a3637da176d00909890b3e1068219052b2d2479c40ad83de4d9c091808d0f120c1401a827504e60b3c1668393065e0e9c384811f086a0a542e6864717021a6435982ed0d42053405686e7245e114c06482f30b56383c2ff46e78a8a1b9c562872b15ee54d44d646e78dce131657b89ad165a131458d472b95f626c458f84c516611b9e561822f09da2b02056c0ad197a46fa350c11f074e07bc065805700b23f340ef816b25490a5608f827507261c240f7878904e6192c8cf8d87052a1a840a686e721e2115a373c54521e2044400594e8886b09d401a808d02460b3c166832f023e0e4c38483a703de4d9c3c482730dce2e045e786b305da3f74a668b03086a1d6466990c9260510d608f80cf01962d6c5cc843527da1062373c275011a048c16782cd065e047c1c981ef0f1209cc3258d870d42446c0a646a18196565c97845fb886e22f21a1cdbb01190b3e3c4832b07264ba46b5864b27e21a146e84123811a09d41c882cf065e0ea408f93170246050488a95092b4e07a401a92cb01aa15442a480a71606106c7a642cf82460c9437386ef011a5424ad38273006a0b3ca788d2c859f05040a481e929620b3c16892ca859f15241ff4123824610dc98b41239b9a066c0c4872b025e46cc640408d859e04dc13a8123072e0e9c350839b063a0cac0f782730e6e4dac3ca84f5114e156c4f38b231fa202341a185fb1a2a54b490f8df6964709d4091839707360cac39b8795059e4dac0f78137114e0e9c350855b13ce09cc96480d5014e11444658c8b2511279e9b589e72afd229e13a8397074e09cc78b88a72a3e09047ee864a8e6f0b3c274827502460e6c18e832b006a2cdc57b8ad7135a2cd439b8b1a8eb30e9c0f7896927da47046ed8b6d07ba05bc2c791a4859f07bc09182cf04ea00d41cb83a70d420e6c195936726c20c74a668b228d4307bc06580591ae6428a091c305006a09d41398123268a1a8466c814902823d0485785230eb22cdc57b8b35158a2cb4592c6710dfa33523acc30524c22bda350c08f03de0c94195839518da42ac6b380d5028213dc59b809f1e822bdc55b8a3115ae2c945878b2d0efe083c35086fd0eb1048e091936b26ce1e5427a929d0322052409b91b3238232041ec95cb1bed0b9e97787151701048e6e78cd9028204dc0a48275006a0b341ca832f074e058c0918fd116060b9c7a65115831a3f426e7ccd9028204dc0a481ef04ea1e3c37786db06560e541d381631fa2376c0d291150c4e4c3a66cc437262e07bc6e68cd91b9d37360f7814d1b9a38bc4bb531783de032c6f190a287ff2c0c55b8a3115ae2c3c1ff8b2ca52b140c9224c6d83de032c94a412383d20ea413980ad12d24fb46368a4f16da06349248122a61f4b248ea53078c96467c71a52e98f1e191c36c8dee941b28343254b23966e2bdc59a8b2515ae2c6c4d6869d164542ae04791b3011e4b24aaf8c812155114e96492e908a5498685783850a464982981d2c9086a4ba64658352a4c32cdc59a8b1b15ca19bc37f8cd48bf705ac2fd524d8b0e08120fbc1f701a937666ec908aa47706a40d5802b1c1947c6395942a93874b9c4dc83731385339e67381a686b30d641b889d0824702140458122a3cf344482c51d5839a37da3e5c7cb20fd4566aaf814ca20303ac15041238752048c00c81df01d60c0a87bc0a50eb143b602b80591bc612140d4813d027e04b488086f8a15f023c964923aa15707bc912814d0e560b3a2fdc5fb0031418e1cd83971feb0a2c8f84e1f9c3e44ca62dcc5b189214a44f74f2f8bb2374a5b6c00916da34e2765c4e9235e0a4a713c537132130ae0fb92c92afe49825b6d44f25911f2e70f92c88f6f43dc615479f87da4562360d5a520c610ec79745fb9c1a059c1cb44a79c0a37ba183c55708ad03461d381de81770c1c3e5405587ee493201ad0af16da17ec06791ef04e6460c8cd91e70d8203442c3804b215600c468b873d0b120a8c1ef8a4f04ea02ec713958d28b2273c9748fd1011e042c6739103094e475401a8ecb1fea007c87687b70f3e0154112924d87e2) (ReplayFast.packedGroup 6 0x229e25a8fde90b3390c228484390b2229c1b78375137d03769e6884301b925a66ef907c925b24b44b48315062629ea4b4ca65062e3022496ca4106262dba468c58f0022086a453cb7906f6278a42cca1918660db45d644818ef61202429d1b90601211e5458a5114cd1ffe07581de8ff74fa4995917a8fdb2ff465347e7802a05ac468473d8f1e1bca395c9e506222712373c4451d550d6e3738a5b06ea0d6c53146e7932e44d44c346af8a6614dc65446a18d4239142168e508d4311142178ecc809f3724267804e8cab37442b6454f8d5e15b2260ce090dd50ffe5658d75157d0ec6a1c8abc85db0bb4a6d8afc868724b40f780491b5a086a174c6e715ed09d601982c7040509ce10c900f042d083e038841a821f012410d40d38a16154a025c20f157500d601a827304ea012c1aa80d3144a0ba40f7810f146e1e241a1897f06b60db45118a1f0e120a2ca4a8d73063a3adc0b7858f12d2529435091ab145e1cf439f8a2d0fce44cc3348523108e03cc2608a2a86870ea41aa83ff0fda287c0b194fa85d300d413a80d3144a012c510810f146e1e24518936b26ce53fc84d854f09d213d451a8a2b145e25fc5168783061e078c63d95050741043e0f7835506de0dd41ae8a1f12fe288c08583a702c63afc69a40d384ea00d4069810f15e20ba457e930507962bb2174c035021e09d4025835501a64dac9b3879529fe13a41398aad15e213d45798afb0bb20ba43fd89a10d3a0dec3bd866f06d22afc3628add063a224c32a91b510a50ba657d869d0bfe2b341078dd305d21dec3ff8afd109e426c63d8af4821f034c9b384f509d24daca7f879500960d5401a8275021e1fec1d8909b260a0d0c189872b0f0617643ac836d03c64f745614759884a269a395c72b045d0d0e06983b1260a00d4025835526d64d9c08787fb29fe09d413983431fba35cc571875906323fea3acc31d023e0ea40f784252af216cc3ac8e1f1fa110961e589a2876300d4025835501a64dac9b3810f0ff613d427494ff0762335421283190d3a1764366889d113e213c40c83a10362078ca2284cd185626923fdc3a90fda21640c792c8821f043c8a187fa90b307bc067805700b204fc24247fb806a034ca7f936709ea09d42ff832f2bc62d74453410f81a600d4139804b0f2a4d9ca7f84e909ea09d42ff87fb26d607bc1aa8ce5086e043a3fdc7fb213621643c189db03c60e8440988970bb235f456a86cc93b726644ce89a90d3e3cba42ccab9163e2ca456d8b31041e49e463d47fb87623354212869d0bb21b34449889f0ff620644ed81e30741034e01a827501a62bda3f6c1ef023e37046408fd1019647c21ffc11f19ca36a2069c04b006a09cc1ff88590c8e19243f68b3701a61c24562835715c9034e1aa873d156e034c4ebcd19269d1fb66b388590c8e17341ff81ef00960d5401a827504e62cdc4eb95a7021633948998ab7166a2b5c3f68b0e9ae70a2c9154d6787fe00d466c4859809600d46b388591ace2cdc0258273006a2b141ab8ae522ca48624ebc9d7135a2cd437d81e306321e0c2ec869927811fb61078d7d0fda4a3a6b3cdbb166d336658d84f116692cde02580350dce012c01a8b3719b10c4e1898319045d2cde0f7804b06aa00d4139810b1d7e2adc59b80d306ba2b940b18d359fa24b6a66ac9b106ea2cf2577c35b27750ffe025835507fe191c66a804b006a1b9c0258355006a33646728d6687ff00d402583ff06aa35cc42c832b191d0ffe6b9878f00960d5469a8d6707fe0c9457743ffab4e012c139803506aa2b141ab8ae52436405ca5883fe9ae71e3c02580351ae61b9a6bac375133535ce1aa8d3519b2359e195810b1d7e550269ac1ef019e032c8764cd9958a0dbc59b46458216191266ace090e7a19de21b867698db1c2439e4c2b879e4fb25aed405100d2bbe3c7901b0de62b0633f86851ba2192a4edc9a9133253f44ce4859958a0db44d64853841a293c94793ed15dd1b9ea578b36884b26a41ba8b2a821f1094aaf92c901aa068c64080a7020f041c0878018884b0214045818f1b963f421a1c79506850ec63c1877f16790bb61b7836d1365034e1d48b49041e2b5a025c275006a012c0698a2505da1b9c51a84250b9a07bc518936709ea28ac51683b1061e28841d48ac11d5d0ec634e878307624f0c429442590b20bb69fc89da81a7034c176842503de0bb437380d3006a09d45ae85ff2a1e00cc10182c716db406c97a4b5d8096034c74d82eda7f20bb2596cdc101d63ada176c6e701a6012c01a827504e62cb42ff811f05da3a0a596c0d3009641441f7905296474e548bb46e781a61b9c591842583de450c88c8425021a3712591d3f90dcf1b9c0698123114d1b9e069878f1a9e1b9a560d36b0b7a30ac922818f1e11034e56081ef01a6012c8ce9119237e00249108eae9583034c42cc04b2b19034e56089db10b24fb40a48fdd0196033c069803526ce04cc21b8b9903be28447a68451160521660a489db158216f42f285ab009600d49b3813d10b22c6a4edc9db00963a0a4edc0cf1a7600b44ed48bd917a1282560c04b06562b0437784f7029232dc8f791c120a92b061958ac103de47bc88d915895830cac8c74a0d8f1e283250ec1671bd1279e27491af299925a601a84e912d11a8601a82730d4228724b4d36714611d6606785b2811b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc445674971a3860a4a0fbc1f700fe01f447341f793d601e44a041d9852607644f391c31b3a07dc140482584e23c2c8b24763852a043a21ed273179d07660ec8293238647dc0a8882524461d6c3c5876283b30a4c0f989e723be076421e88a39b3a0a4a0ecc29323be228c8fb81d903e6279c0ef9309104a41644b8846f1d8a41b473e49719b3a0a02451c27723ee076414981f313ce077c08e8dc12b92228c13688250afe10f2451c75f24450c069b6830088e709dc1c3c79525ad0d0e7bc8ef704963ea2149cf19052625c40a8429382a21ae470f89e708e6228c1498281070e48947a9811f221611c2149c47303e20f0c3af91b111460d0c8f38a3105263a02451c4731c3e3c641a18e4b050236cc91281ef0242228c76590fa914749946c38f5288e7387c4f38825114635cc0ec89e702a247dc0f891b10786054c3af811d086600cc1038ded0b0e01cc92284729ae7209470f8f190686392c140922503de04847628ecb1c5235ca725cf19068607c48d881531d963b1487d48a391460a02412c9e702a2209403381ef20b138e60f887970785387e0a88cd91c3d38a672591fa9c3f387c01a8f19068605446e387891462443c35c8ed29c3f1e5c0f881510d720f0a66cc10b086530c6307847083b3072c0ec815297bb084413b4825805e019c6788dcb10492db651a8a210616287a50bc3bd24ae15b24f3c1c924a50d0e1a181511e3225c2307c5bd24890d0e78c843702a247dc3078a1708660b1c01982070b0e0d0c1408b6d02a200cc103860f13ce17fc66c915a93cf0544219810b23ee10dc3078a170066081c2c38343043a50bc16c827704b23c6471c89e71e29285e78c81511c5210cc1638eb71c3e279e16b84f117ba30c2307c15103e246540a989e70c1e161c20049e783e23c640a891f71c52279c21982c7021644ac16c83c32142285c3ad836506fa0d3c5ff4f37862e0c2456d4f1986c205423a1c6350e8602dcaac4ee388e202d496a4eb5979e166a180cbb707ae3b142e283009ce701fc03e88dc9c9739cc1fb8e4b049a3ad2739cf5d049a423a71cce29047e38e48ae82271ebe3b8a714ce291e6e3c6473948d18c6a23427afcf5d04964092770d0c707e20fbc7704f37844608847704f19844e08847fe4f1185fa137417d4f0b84e20dfc9c14ee3a1ca089c7714e819d023c2c813824721213c2e126824b20253a0678c8f5f04923cda71ccee31c96092c74048d1816e09b2404cf0b1c72089c1108f108be308c4404423f84b217c413b8beb047e234411e4fd584da09da2f8c2590be13f362b685030d693ef6008817100913e5e1bf826f270d3d4e13b8281015609b27a0d4ef243d3cce960827a9e173cc471f82251e153c568038f151e653ce607382a09e5f05c469c4f09868a05c275fc067013506be302877d035d3a6e07194969c870a0c8b0423b847609da368c25d2a3d138636e86d11c85137e967914d2216137c27085c70c1d390e3b08d191f3d38be302863e9c3f0fd41f98ea89bdf1e4c6f74e0f9d4e1c647554e03815649aa6f7c78f050137663cb8d60986f039c14f4c0b9b7211aa540c34d069e08e45404bedaaa2302a5f2cb6906ba2eb24f2c35706de2fb213cc9e517ca0da461b427784f209da2e5c6a90b95374e90a91369b9f40cc1f2903e8b9737542e54dad88ae11442878c8a97eb4c7455049df97ea277c9da8c2097c736b41ee436397c60d8c6194dcd897e3e723ecc89f0fb208b2454c3d311512fd65fa89de9b93192c8cf95268a5b14b450145cb8b961d824b5c96b0c95371e13b92d7050109e601a82789b7744445908af106ea269a4f2c9d913c936b68f285029b534fac89b4d87870e54c26bad30708a12beeae192eb257d1ffe0e78afa81cf039c3ff4d59889a11c45084ca79ab247aa3c8c7910f161a425e1cbc3194d35cea238a350d9e42a26b3d1cb088a3ef22e5c2130b9534de672841881d7441c32d80d181d6039c068829a8a9b08bc2ec854c9a6b339420f4d1d8f0e1bca682c6371a3133962fa91a68bf317d42fc918499af142424e4cd587c23eba61ac37d06e22df2604cc0911952f0e2ec8bc31869329e5e18a6a990f515470184bb21d531f63a7931298f742147a981751f8528969608a2498ab33ac9f54c41aa4e30ae466856c983f12fc6c446b18d6246aa2f1c58f0b12178a604d2c10c252ff67ea84bf21cd1bc63b2875b0de1276e4ed8456942b12a486c49fb93f628524efc9d314120d744ef4bd99b7211c25e1c5d70ba629b25aec9f10baa27ca59bcc4d14e617546254b0f83c2301257dc1c703452bde3c78dee85cb1e5c17241d58562075257ac3711f2d12c6258901895e7047c85a4aed8556417a572c36317b119d61bd867495c7149c63e416783c6059a56ec1e71a390bb697382ec95af07649404ad5810a47fa566c7811b8d2b0e23b920a901314dc404467b897e19ea224c0250891167e316859e857f196c15f43ab875636b255fc11f1b512af63c5909a86470c8c8384ab98896335a55bc2c10672162c2c4952904850a561068294955b00d413b4a6783c23152114c3110451059e2b08c8681e3059c0784a6586e2310252dc5291785295e1b48a5690130da44044a518a622862520c6af140528962119144914f12cc45349db9a0a114216bc2d717720c4460f49c580d634da4c3c31d1175) (ReplayFast.packedGroup 6 0x1496292852c9d8711b423580b529a93a6e0e881c9034539be77083f307da0fd476a4e4b868e1fc40ef4d5381623b0a65dc04508e1316e86983f71db130ce6a9832e97ff13c42758cba97cb15d40ee92950a1a34aa50ac1950316077a509c93912c60dd44734997a18212b486945338cc64b0a1a3c1df068e30da298ca050906239a252c4a50a6a14cc53e44a5932e14c44c4436386c61292259d0eb095a436a1b1c4b9096628521abca1306c60dbc1ab8bfe97ab30ccab7452d8a5a316a4b3c967229a0cba2a7c12109c61d742a74a1397ca2de2330d4032a8e1982252cbd5096a129486e4661869a0d2c33094808c7f175431f452598b614942998a129c4f42fc25690ce94832904624454f8eca1db42a742bd857a0a7408d814c9b1303b4aca4cb180f60302619d2970c7d30c63b2876d0ee2153a068c0d1053930a6960910b11a12efe108811f15ba48c25c0cddf24612aee0c99060954706640c78a0a94ef0624920473785622862172d593097e12b47e740bb94ee0b9439b80ba94ef02ec3fe82e51f792866858945c8d57003400a8489040d0b9617280bb02021b8c36b878f1102191c21b8af72232450c0058a190d550b968ce80bb02021b8c36b84f909ee13a42ee85db110200d41d281f10ffa2e046768647198e1c2c5df836122860b9461882c10aae0c1c4548ca71286388453980531b11148638585209433191c5c0827724e61562423c64715ed157e44a855f045d072e6c68276817702ec66c80bb1aca079c918811d039655ec3ca8e6e8eeb1e5c13b430d861a1dd216bc2d7108d07760e881dd25291cae6c9841285e713ec08040bb8e560bcc05d81cb1c722864614912b15761e248cf8a7686b30d64abb89dc94333adc45d86ad1d362362395c72b05e527363c492d68e5709dc3c481cb25ad0c363958319061a2732174ca1905d120965f1801100263cba179c1cb104a4c243ca82f294ef3ca40804947928e01e44f74825904a30cc61480bb0396157480d88a911761f32412ce39186630a405d81cb0aba209453b8a311012111473b4a779ae63adc13a88d8904b00d441288f714ee389c5514825904a392a619c0bb039632c478c4a19943230cc1be89e294330dcc1b88a189e5307c471c83a5104a1ae464692411b8a135a78ccf291852072c80d88bb1e32294a794c0bb039632c40e58c29203622ec5dd8f1983e238e4632c6b92af522fe45f8c6496db44445b64e01886e41fa6d9c7891f510f7e03495f6817702ec0e583df005e00d48a78a490202018c83f40bb8176380401a81cb25f636ca700c1cb1aca00d4a1787971cdd371e97d80351b67371c3c48db2817730a40e5901b117638e401a8dc7017609dc3af95030ab130a60e58ea492e301ac83f44d983e6543a173cd3903be0734058801884f301ac00c42298b7a0f220e5c1cb228508861ad89df04f20c6418884d88397072c2d685e50b7a16ec9d58fdd1c0246741738649257607cc98486470b9a4464200843700160034618897124aa10747a6822104ee156493982431e7a1bec6144221a44613a4984803504e2477c895932d1aa23c646b9822114e623dc77f4221844208a278ccf5f1e323ca2618d2411b8a30c24b8cd652a1e25c2173c1cb0c924aec29f9353261246742d6911922861144004800b1fba3804173937526c9352ea3e902296db2b4c58f830f15e10b9e13b84371fba4eac6cc82e6944b372c918471f80d6352a0e5c1cb203115668b7826c887b11fc48841cb8c8e0724812827704da072c32480350ab216b488c85e5001610f22acc1c904ee09b40e5919d0ab216b488c8e010bca002c2de8bcf08e228946d687cc8ab3072c7ee81c904ee09b48ce81e70b6616b488c85e5001616f45e7824308e21c243898dad1c42156438f8c6495772db479b822f06222aea828c0910112372a813c131202d40960f8901986c255ea80bcd1b1491404e0718d28a01f49fc46592f8a00f0f74922801102e13ff668a8df69ff70f5c1ec858f27b13fc68ab83f507e6393a658c79508a2467c80d83df1cde339400889da993b239c4ad852f12c5251664e8cb0928725344a089351262250c0da89449d833fc42568ed107c23b027f8cec91db13f9e21d90c3095e3f1a7f2c4d10a2539761f08e5c945f444c8bb42219cc608847b84a21944228dc5118a2b145e06d45164229989a313c5a58bc10ef608a27efc3fd013e44c2725ce771012092c7254fbd8f1e3ea601a8dc69e933d2437d4f5fa44e15ca7aec72f19b53d26312862723c12b063c78ac09e3307dc5804f158da60402785cceb0aa539cea37824d22a523de739898900f223da77bc78f15ee34a2476c6e3020104a609488ec9d930f847644d899cc23b646c48e8e8d5744641b0800d0d5524f62228ef691db02d4a9b48e391da24f4471445f99e2117c6bc46e78dce38fa77bc025274d3b2e2f793a69d0301b420f4e6fa5f637dc8cf91c49c9739bc11382211fcd26464c8837d1545389e3048e271ec538a638483929c3f4b0ca0193309b6700c4a289503259926161be83671309279e7558ff1044a41da4eccd1b012925c69778b80914710e47584293809a37f2143d3c5050d09e64ec827883b3004c7de410191460a4c4b88281020225c44f391f7052607cc6e081d91b6617fe2ff8f489b673c647524d878bae2ce26b9cb07144e)) (q (ReplayFast.packedGroup 6 0x265a110ca1b185e27ec187837115a211dc56c41db87b603240f7808719e20b4406f8cbd20fe1f2c0a081db09f208847cb87fc844314648ce958d191e0ba20edc3db019207bc0438cf105a2037c033802f130a32f483f81410262379c27d835b03b63e5c8ef41db8192019c752802f006a471cac691d3058e316c17d822116da05bca069055061a17fc0ed837117864a7c25942d187b6021c03382d1006237c2168c3db010e019c3688cf1019207bc01a81851a5e37dcafc845f00620b448f786bd23360aec8c1958d054644cc1938c5b0b12162c6bc8331069205bca408a8108de130c27a812909ba332c53444dd950e560c26e8c1b13f60dc458d44dd9fd2424c860446f99e201d40f784fb1f9a0d6c2b78ca72222137222fccf10db61bb48c2834908bd0d6e9a58abd2a224fac2374087806a0d6c27c85e7010d13765908af11632194c4d3408787b603241ad84f503de021c098802f1e1210dc65e934b1bee10dc0f78e7b04ee1e646cc8863104911be82c83d8810f0d6c1ed8a1d1bee07bc0a5811d086e13d40648e7b1d8a516426e827708de18c482c9347010e14b250ec35b09ea0f6c0648bb5064e287413b4bb5a3de0f6a1adc3db233a0d6a4c2c04d00310d6e4c2835b0ffa09dc1ed84f7019228721adc6b9130a13dc21b835b07b6032450e82770f2600c435e8087013638548978d111ff9287673d8df6844f3b5c11390d0930b0d6c0f7957b09f626144efc27522c1261621b83db01920d6c0f7957b0262346c6b684fb006a277c137912b18ca37b435e919b04ea161c62f821902525634a518ea518b62f7c50d90970666261473b83110e362ed24c2ca31130a28725efcea517be3fb473b8ed520da1b3a5efc9911461295e1188a5693bf10dc1ed80c906b607bcabd907f0262346c3e58d6d020a09dc5ef86bd04ea277cac68df71d4a316c885822104da1d9c1a64bdf86b607bc63249df8e82493ca0d435b87b60d6c19591ee86b705041ed84fb05a247bc15d831d064e09dc1ed86bd23de03246fb958d2216133c136800f0ece0d341ad8ccb13bd18de31b829c87b707bc06a80a9014e0f6caaf8bde9bcf00d42f34bbb9872312c6228ac318991466037833f231605c45dd8396809f01bc19f918b072e05c46f68545009e14622ccc13101be41fc6f38598a14708345a4950f248233ca846c6e30bcd145e28b841e9cfb2edc44084fa9bb7329c851400f806a44ac0078f52992b161c64a43db806a04dc1ed84f5030a07bc6ed8df687b707bc1ed832719a10d1603780e7068a46b265bc4bf21190f6e85583b9028207bc1018205228600242c391bf07b639f465b50ab83de3342854c06f068a4fd461b50a39e963122046c3211d6e22ec3ae865f011a0f0a7d6c3e71f590ffe2d2861122da4542176c2ed07fd4286737937519a5426e7c3909787e20fbc74a43ff93860ffa844cd4f1a760b842c59100a0bf417c45d4e7da37a483c73e8175049a26b231bc6371c152a0e82c807318511b3e3678a82a043381c1f084271f5d3d9e7ce8dcf183e381a6c3c0db084d1b3e3678d869ec3434c80f90d1207e2bb4843420f8a22083a73dd2cf04da2344a8d4a6f94de39ea3cec5a90f39376e96491b31bb53cee79d8f6708823d8279dc445088643a2387d0971fc20acc87742b987523704073870e85370ee413b415f97560a6c0d381d302be30dc18e82a085370ae40c68dc105353c2621b926e8e1f01bc7844519a6ba4854121870f0a31195e2e9865699a3334406a4ec78bb2175c6674cd1815609da541c6cf146928766688a8282d705ac50e4bed82c2440c8cb8d3493cb27945f64ab19d8e4082062c4391ca102968cc80c5014a2ac2112c2251e753d5e7ab8fc702ea4222848ceef08823ba27dcc441085a3ee261ac099033241824e1cc3513853cde5b092f71739382e79b8e0a957702640178aba9e1b374413d4e41864e0a02112ce41044a3c32052c0a1014a242a665ce6319960b92847c295043d3fa67f48e8f044a40fa132c26522d112ce86f84b2a10b01b45ec447b98e6258423d8caa894f1774253506b8b5a01526b2d2d91ac913fe3be84fe9e5f4de47974e1f8c26387a576c24915d90d7e1af943896cf0e0499245f78bee2d9a01bc3a9006d013e004804e8f9704fc3e54ce783c24b8a253c78f094d07a60f48ce68d0307bc3404d659aca4a4a0b4c52f02d135b60178d6c89ff11ec27f4bbb8a8a41aa529cbbb14a51dc63b892488d131a244ae4f718cde26ca63dc57305ca088c7b84c2b9c1a06a25f3c079137d0de6368856c86bf0dac1af837917cd14ce6158c7a8533038c526853305314206895828086b30d64ad0507180f62432513c07b144d36a66d488d09c9702dc13e4b878c6a02dc7254b6784d249aa131c26304f91ab62c886ad29dd0d765c38b6f06ba2d9a618c75d18613b6eabe8eda9d473ab42568ea2a0bf1db46c741dd81ce0a620e4c1c903b902f605e8f3ea0b344c4236863107b93b0e89b8a4f1d85330e4af8477129d30ae6158cc299ab0fbc66a495588fa11d423f8954a0a70744238927ca04b500c20f50199aa611c27afcba9090624a279bc3a705310f1e1e381a29e5f4ea412b4ddb9bb64812746c3e51d193ca684083e71d79316e62d8f1987de0fc47764ee19f8a0fdc7304c2b82f205ec77e4c0f8936303a296c56f1855) (ReplayFast.packedGroup 6 0x4d2c4d589b3090e1dec337864b0b9a132e362889d109e20ac26544d38796269a251c04f0501109694889b081fb269c21280fd0a3226c43c085d3094503f629289a1134e26b43a7861b0c3a26944cc8db7258244dc94891c3268e2a444d583cf07fa26c427485231352121c07e44a3934e26b429289a109a607cc28b804f11be190c43f8885104e20ac41c8519136213c41fd83cf0946269405192a3135213d42a7857b1ee1128e4d389ad03e606c49a59347152211ac4d985230945153e413889707f61b141e786992895149602788df03ca269c4d681f325224d2c4d889b309e219bc292452d8cae348228bc04f0a2e237a292ca5512fd146e21988d88617206468141b18a3226c40d884ef135a55544d441b1861626bc31589990c52269401a88df0a3614644d889ad2aaa26a434e83d118ae20d441d884b0f6613340d8851723310c2e28d8519136218543b687eb110a20e402788df06162b0c6cb89a9079e512c4d6451b892e269431489af09a7120c269449788f211dc24b4519a52226b228bc05312fd13764ba95aa8617269431a8999014226b431a8999074618a44d787810c2a1db4aaa89a909de1fac2e987e50ac61a7443f912d041a225c4188305117626746be830b1342266c6cc912b133e1bfc4d944a3894626a2269c04f11bd128e1fe840d13561bf49a14497935e00d446f404b9556012c50f4379a4e60de211bc5ef046d121613b829b17b511be5ff87ec88bf042408180191c1a25c221ac1310212040c0f38435002201ac56e8598886b090c1208d8d175509e69c7804904f241fa200c2ad283d0fb612c823f22c90f6e0278e40843f4e4c65d821e86c70034009805a860700f405c42b99db60fdc25942259fe608941258a6f202907be75e83f7213105ae2a8874081ab425c74783f7207d032e2e0958a8193125ca3440ab892a31a43028c668153537c57c40a7986e0c0a047c4d31e0d022e6b48afc810b38f42228e9680df4024645873a80b31b8c148404f886e01648ce804e80b3013c9fc8035009e003c0f7955f01aa4b2464080a700b206145c04059801e029c0548ddf25b9015e2f08f9f0dba3412027c04f019e013c02c8057001e07bc037812d020605ac91d818901963262037c04f00b2015c00781ef090a02141c580cb04ee378c8be908b1b82447c0374085a31e013e00783630216013c1b182d5006a0d8c007810b157e0c9c855808b011e02140f78df71f5602ac13b813701922eac8938fd102ca442c6d4832b23360aec82a858909ea133c9538c61194e0ae47b040ab86c60c9c00780ab21550d8e8f7800f03de0354aaf80a701522e0400781ef01aa029c96480a907b625a20edc7731e1505ae6f08a1481572b5414d404f801e07bc21a400f886e003c9fc804f03de003c055919d01a9013e00793f9009e040400784a3228502be3a686c6801f013c22f84dd025a003c05581ef00ae01640b586c9015e44dc0ed406f950650143db400f88de1374082845f025a05ac02c804f006a353c20086b904ea37846f48b990dee161c2c58c9900ca48f48d5807100de11447a68277001e156c21f91c306c614947b083ed21c1137622f81ef009e05ac0a7812100ae1edc69f83dc87570bec35892f482d7117c027813308de0c7426e80ab075605ac11081db83b61eda273d2a704d9137623784a3864e09da237d18f08bd076ea118587280a508c2c7859103b6153a22fc04f1cdd0f6e1dc8cd086b7140c1ee42bd9ad60af2148c5df269d03c614880f0869301c428b87f0861b29ec53c8a75158629c215ccec717e909be77783e72165013e02780cb04de13e427b804f027e04d402c805703de00d4067843721164fe48c78d3b1a9e2e6415185870b1253246958d7120a636fc2288f4d057215542928fc3217e361c86742b9a4fa1144630426f809e10dc065908b019e09bc27a813f026a016402b81ef006a0ae496791bb173236fc69585e71a76353c2c490531e9a114421f82e517750ba61078f4c857309bc15c804f03de10dc09a80cb0f3213d401a85e7027e016402b82e9231e353c2518b99225634ac5f182e507de373470342e984de013c0a482b923be10dc09a80cb268e1e6484580cf09ea00d42f3813f00b2015c2518b9905a2463c6a782c1054644ac2798be30ab611440388de901ae40847b342d1ab0650f215cc04f086e032c09a814900b207bc13b8b9905a20bec59682b920bd0b460f7804f086e09bc27a80cb026a09dc5cc8d2b00b2015c251908b027e052401a8221280a0b448c78d3b1a9e42242c3858b194e48741cb86b50e610b462f382d7100d09be0278149026a13ec13780cb26e2015c5cc82d1043a442c2c885c703b6139a168d37103de458409480e70d0238aa137c04f029239f409f813500b2015c06780cb086e422c2518b99231e34ec6a790890b12162c95981db001e155c22b88a9194e3122110cdd31851076e0f78b99117904a628d9160810f52d4a1a8aca809f0f6c0438cf1019207bc1688131119e32f4027823f2a59013e0f783db0192021c67882d1197a41fc06f87cb0282233c0178067130a076c98484cf0252386c027826f22564e1c0b7953e809f07bc1ed808719e20324168907f01be019c01789850282076c5db84f71bce233c09484cf26121f2c01a804f1d4a56348e98221061a17fc16b83711786))) (q (q (ReplayFast.packedGroup 6 0x1f9a087c1e7074e058c04881030212034c068806700d62d0c08040d3912237ca068c10b020602440b1819f0ffa034c068810f03b606740cf81090216040c0b183a703ce363411c83c71be5076e027827c821f058c14c834a81a70424081809102c60e9c0f3804f110244146e080491b1a354c8b492d9240e4b0a068c78f01a20d3c88486a281a3331c903409182c60e9c27c84f701220344081810b021241fc6c68d5301a6067c0ed8e1f093e4be42a987872432267422f8045110218da069c09109f2013c068810302c60e9c83f81091aa638846c6810b028204c409f84f703ce2aec87f8b670712034c440925f052e012413c849f1bbe01b47a58b03189225cc3568e270952430a069c27d0f1e02ec4d18cf281a3024427b84f902c60e9c0f3804f086a09a4069810f01a21dcc0ed855307021c4c97c900f082e338c9608cdb230a1dc40d3c73d050103460278269034e4b04644809109f2043c0f38269034e087c2a98713009e13dc06992f90b3e4b0421a8163074e098c0688325023e543c26d8cc484c7162c32d8b6b22be119c69740d1874e024427c810f03ce09a40d3821f0aa61c4c02784f701a64be4604956701a250c42339185231e48c210fc1630712152490c81a32b7e11b20d3c10f012213dc27c8163074e079c0d385530f0e1c2494a41a784d213dc0b181e7074e49142c892cf1102013c27c809101a61c4c97c88d5082e27040688dcb00624b6a087c04f03ce13e427b809104d2034c0b183a7034a2ecc0d3863526ba0e041c484d7021e4b3c92288811a61043e027843103ce18d427b92c104c6469412b858f0bf217d4a87821f021d098e218905908d62f2413144d7a6ba135c2fb93eb08d917de9cb88d30ece469423544d7a6ba0e9c96792451b52163c67793971ea209ea069c163074e127c3b980d30c6a1274913871324fe43342c892451811034e24f83a701a6154c2848353226e11b49228d390b1e49ac82c446d88d617dc2364269812213dc27c81e7009e09a424f86d109ae076a368c49f02c6069431a8431093a0f64389927f1812433226bc43504d2135c0eb84f7093e1dcc04884f9009e058c1d381e701a60d4c38f8db5230a48c412d830289af058c1d381e72116135a134c43502c60e9c0f3826921160e9c0b184d789ae37da134c091009e10d427b8163074e079c0eb8269034a10c483083d9005237da134c26907120e140eb809109f20e9c2a9871325f201b4a93841d230a1624955923084d3075c04884f902c60e9c0f3804f034e068c70f8c35117a4be401485531b8a1c2490c8269230910d602786e91332211a087c04f0da102460f3804f021e02444e09051147e10d4423c0b3050110d6087804f03ce02444e09051147e10d44678280886b043c0f380911382414451f8276833703ac1a94091809e024405b8c89009e066c04880b7133209f20cdc0910f1e266405b8aac8123043c0b183a703ce02440d281a70702066c7de804f0dde1fac6e2419b809e079c08781630122069c1c08280812302441c084a30f1e3ea4059c6d7108d024621a84f701660f640cd804f03ce043c0b181a301220e9c4cf419b8292066a21ac1e7021e058c0d1808903ae0e9c0278aa30606011c6e2819b8dde37da087c163074e040c084907f1aa610d42a3819d134a10d42a8810902c60e9c83f81031b1a066c085814103ce4b0c61d875b053222044d1810e934b50a422844358212058c1d3907f020636340278d530336042c09881e7242e282c66f804511020a6452685950869066e0cd819f08ad268e301926693434554181499f999237124cec78f074e31b4396867f0d0a1b4c32a499b865a013c440925f11b201046b292850cb60d8c14f4999865a31fa4c2c1cf03a646220fac78d03e925fe2d4867c83eb07d41e1497582da12824b8c2c1231d0bd607382f51f3200624b4c21d0b223ce2356cd4b049631da147c28f0d591f7e2d687de84a316b4128884e91bf1e0c18c93c0919f1e3c96b48bd88622a8c04c421fa59e4b0410f4863802a002c11c8d8e8277013c09d813113b10bae15d82eb2291213e2f3924b017520ee18e92369073010467f4829827620a241ac6a91a3920a602790268fe3013c13d405b809e016a3eec7dd1d320fc482147dd8fba4fe482747dd87de410a3d1c5ad0b7a4fda041c05d0fba1e8c438920d01060da41da47ed80e2422a3f5c02928a2455440d8cc88fcb1f9477683f31dc91f961fa83f721cd1f2e02495c88f6716ac371869918291d662b68cdb255d1d1e70e90648ddb017c9e5932b26451b6e5db8a4f0fe91b4605d827e848b375412246c98eba304a358c7330e5a1a1c69146998e661cb468c8eb48d034b9410e80ba824b04946074657a6da02ea31ac00d00264ebc7c945e1992a16bc86b45df89aa4a52215cfb9085517066c7827a8b33188c3a3406fa69201ba2bfd2730bee15b22bdd38b26560ed22a7c90300a6287a292cdf50de114668388b008a2f078403c927a89cf0dfc0b844d383a2058c27344c9825a2b7224bc04f084b00b4a2f40a79382029a0d8cd4f020103f64d68425134e26b407e89af0f2a145c0d884f10a32269424b84d31346367495d84f50a7e26a44d5869d07a2121c264884d0c9620a42e683fa8a331d644d389ad01fa26bc0f9857f09ea26a434e87952576148c27881b11b6e) (ReplayFast.packedGroup 6 0x26c16982af00061d04131871b08562c2204dc5b7056a01a401882cd05a6466c04b809b0b12440c0d942b5856a46046bd434d80624a7a15ac2bb059a16dc2cb8069119a0d3415a803105aa0b4c13182af0e36000c30083332336026c57585890a924692300c2631efa3dfc21c84ad16010ad616982d5057616dc001806904c63e1c30082b5097212d47c68f8b26f60f847c146019f0e10e458045b785aa112c16985b70c024674643460185aa0b4c22585b7114e098c25c8fd307ee052473345b7859a0b54225874105a6098c157871b00062c822dac3ef1f0d165e2fe8c551af10abe16982cd055e1226016805b00863e841f08fa2855f0b34169848880070b4c1668003055e3e9c9fc84899cb60d0e1f88fa2855f0b4c00182cd0ca9000e1a18437049a0b5416982630576000c32882ae80070d0c21b82d3049a0aec00182af9dea46748cd8f8f0b1235e430583f71cad000e24483f705aa0b4c13182a30912008480e834307da1c6c2d282cd05760c142da919d23363dcc7ed85890b1635e41988ceb000616dc7d785970cfa222444787ef10460abca418fcf1af63eea2cbc2e51c6625ba001cd790662019c13185a500060b946bd85970bda3eea2dac2d505a6098c244824d1e06446400485b5096a3bfc78093771df20fa477e45b5a232002c169824d06860fb4778848905aa098c38d82a3000616dc77c83f50f463c02244c24d06860b4c2da814327f2467471b4143886e0b4c7348f030286466c30584888b6b0d0c1f6843705aa0b4c131871b049a0a8c3228e371de234ec2da85890b16271493684370486000c77f94812175000e0ff85a50cfa222444788651a1a208c300800323f119161a1843705a6466c03385890486182c1f78e608b2f1d442cb460ba306096c067950302c642ea1a1c2d3059a0d0c8ce86450c16092432ac3ef1f45182e16982cd0686466c2c48587233a191401882d504c6169415d8d3d1ef23ddc38d81ff0ca2195472a80cf028645e441d809308463db461d85b50cce3dec2f6886710e2182c31d8f7c8ccf0c748bc80cf089644ec5e2811b02ca0efc2109307044209ea32ac2d3059a0d0c8ce83f70c890d0e1a18249049a3bca322cfa704923e0231bcda30c0a1df48ec460d8f0234ca057c745015d180e0368d53083917e616293f28bef0364328868e8b971524aa34289856603643288288801f048468d800e8b83013c04c410f8e02043a2cfc1d1130915fe2d3860c811b07c40464553a5ce270a1a3c76b068d06c620581b08a0f01143334265808a0992270c20d16921e2432a44db83a235621d4c3a90b95135e7f29254895311147f343a5874a285a007c00f19990d1e3318346894f10dc80b4467886e3512143c5bd050d116e02788ee86bb27941ae443586023e92214c1e718550f1e47b80fd144e23ba1d8c41f210a10620fac1f504ed0e9e1c584e687130fbc734435f8bda10a49ef914b2252120c8b14353983a120c49c434f917e290217ec77512d50afe117831116c10af69fc8100853311142d38b2284c7098c73683f11f9109e6027845a84d3010402d4263805a4fe47f183e500b6010c7d9424183a2440c82c423b925211e45c54239a59e2344a9e8e7a8377529496782fc833710dc0cd88290375087e1fb8ed0839734ec05d41bb8336292403191ef005e453c1698437193204020cdc10b23dd049e09382fa82f3161c10d415d82ba43f483a415da1fa12b4834414da65e48e43b04133823635846ec875f0b81046e14082770c5609b2087c15d0a0d03ae0bc84bb01a3009c07f91e9079902e66278c4717d22f044028c4481230d7c3aa871707620d9c1b98b6480d71ff4140405783ce013c1d381630122015c03580d1029a2eac0a7803f065a1b642518af70c5218ac8aa80b881a301ac048805701d605449748057012203ac068815081d70244087806b00ae075c07581e71192058c0278133251a309c89c811b06a609b46448ad68237024402b80eb0266309c08d8381227201ac02782810476129a08dc133009e317408d92c2821f01ac04893f90c8903ae03580570122058c1d381e7009e1b940a880eb03764b6a075c06b00ae079c04886e5029e054446481d70b56058c1d3804f01d61dcc3ab86030d2a1c34270872122aa18ac120406b812201ac4e595ed03ce024402b88c900d61bdc903814f03ae043c0a8819b147e128a0cdc04f023700a48289436821f058cab3819a80d702440b1810f02662eac08d806b0de20d4c1a7825b053501ae08d8057021e04cc5d58163074e1b5437081cb20fa01ac1a98f5101a101ae035857e8397043c02781e702c60e9c0ddc0291991046e048832d023616542c5865b25161e3c251411b83ce015c087804f0122232419583630539043e195809103ce015c464810f057a1dca087c09100ae06ec08d811d25ba0cb419581e71192058c08782bf03960d4c3b38603043a3f520e5c0d1021e1b84196827704ba192a087c32d009e0a0404893f081a30cb425140578206042402b832d025e072c5d540578212040c0488163074e079c02780d3002208e4264805711021aa496c8c890df1015e1d381630472326406881e70122040c08480d300c643fc5b3804f1aa60044264810f2432042c10f8263184e331c02b42638fce4e5c32d865f19121bd211cc0910201087e37b92072402)) (q (ReplayFast.packedGroup 6 0x50c0428095010203c415180d91d0e0aec07583330492169c0688e630cc22b7a075c0f1054605d472981731d0e0ccc06c80eb049200c41a540f18546194438d84bf15da25fc447882322a210e473f4081812a050c001808501b2026c16682d505a60a8c04080eb0e3619ec0b983291c9903ae77490910b4e03aa040c0950286000c04280d901360b5416982a30102169c0788e5302ea11140688e6307b63b3c222824d00be0fe43d087a7225221dc9ef857f08ee3b62078c09b05aa343c0a1919b1eb60ca48ce85870b12380c89387e528b22862040c095010a000c15186510b4a1c6c0408889097e19f2040c0950286021404d800305461fbc41e84010662020438d8651097e25fc0ff867b11160d9443893cb1c8a4fac1ed84fd0596392204ac143010a026c00182cd05aa3bbc75d80951d0a10ac33d83b70e3a1ed43dc8ee70fde20f4410840122a20cc404086a127d60f6c27e82cb1db9025616a809b1dde000c0a184bf0b52021432882cd1d760a8c19980f1080239443f987ef006247cc44483b712fe4e040b9837d0d6e0a247668069012a00d42f38eeb07de3b5a215c17302ea0ca4728434ba28e4a7c1a58ecf085a2b7a194c0311d7d074e21c8ed8810b026c00182cd05760b54151832903a610ac74587dd233a0212215c3f105760ca41fa903d07ce1e8c81943db8a124faa0e9c3290576026c0e9904b0f461c420e9c09b05760fd474b4085897e1c6c0e98e3d010a04921c4d5011a590ca615d809b01a90c7e2618d84830b007c2fb41438286026c16a8c5b030a0a8c15d80030136050c211831f1d2a0fc481f431f81b2109a0c2c2a305aa0aec16680030136108c1fb83ef1d623b647478ed70e3612fc8a886510f39050e0a185ad0b7a179418f8329030a00d48ce92e908a248548858277023630a4a9042af844209da0c2c1430b7a3ffa0a1c5ad233616b416682bb02860f6c1958fdd27561794157954f0f2a115c22884370a7e2f3c0c28714855f115c15782d3059a16b40a1832b20fa17942dd8c0107120ffe2a289f887134eac2b384a0855f026c66941d39c7a093474b418583f60d2a0a1c14300e211420a1c1d10b5a050c2ca88591a1611c20a1c45708a214440e981d10b5a2f6442c8dad1c6a163c37585e4824b07fc2c183fe81e305d401180d90ca20ccc8e680fe813700b49fc804f28be05243db4081a326466a001c2d30006026c7d8808107c63f5a04dc2d3000602047eb849707ea39aa040c2d30006052473583f11f8d000e16a82d304c60a8c2d28003055e1c6c040814301361114012901d03fe12d4078858110e621e433c86b7030a16b42f293ab0b7616f4092814907120fc47d643899cba39820c2c2d3030a05240d9418585aa0b4c131809b055e1c6c151814303fe12d45fe83ef1f8103c616a82d304c60a8c157871b0286026c0ff84b5030a3f041c4818505aa0b4c13182a3055e1c6c0a1809b03fe12b4012901d088a020400182cd05760a8c7e18fbf1f0e133c15a8cd71efa03a407892148713061404d844501020abc00182d505a6098c16682bb05463e1c15a81fb1ef904961318fcb1fa6142409241858c720b54169826305460abc38d8143013607fc25a863b07e20e2473481851cc90e2631d82a305aa0b4c13182af0e36050c04d81ff0292098c25a93f917f907fe2d2867d24e2226204dc14301360b541698263055e1c6c00185a505463bf421c81ff0cfa0fbc4458f0310e2160431c95b283ff0b4c04d82d504c63bf425a8f0107e2052471b41fba42a232c67591c882d74fac67592148287026c16a82d304c60abc38d80030b4a0aec2c186511dea11143088875104622642c1800305aa0b4c13185a5055e1c6c15d809b0ca23bd4222861110ea208c3278f890c9a02043a584b51f1a3e2c9cc84cf1f0605240b5408181360b541698263055e1c6c00185a50576359c0a185830ca2184477a8f8510ea017c88b80250f4a020423c8f8682d70f9c72b414385a6026c6b382d504c60abc38d80030b4a0a8c0a1867d111e222c41188710c2217b444c8efa82870b4c16a8263096a050c7da8fb707e2052472f414385a60b5413182af0e36026c00185a5054617b49e5887310e221e433c86b702d605240a181b39dc20fc41c4416ba79621d43d28263096a169454c8f01222e009423c93e882870aec16985ad0bca492c2d8886703f607fc7b7409ba33a026c1698143085a10e47da4143828606cc04d82d505a6098c157871b0006169415d82a302d610ac2cb82b50a91165e7bb85971ef505ae01882bb2336451c5848589280235e20a1c03105aa0b4c13182af00060b341518423028605ac2a482b50b6e16d47c045b785460b54169826300060abc211809b0a920ad4166814302d600c42cb8f7b0b6b013c8a045978ca207fc38d85a50bda4f2c8bf887310f2173c33c454985a60aec2da8f8e856b1c6c2d285ef076a21bc89187ef056910ae7c78fbb1f020ccc40a41438846026c03a82d505a6098c157871b0006169416682bb054610ac308886f22461fbc2a48f8f1f8a0ad47c083f10285152600182d505a6098c157871b05760a8c2a486510b6915262d2861110e621e4461917f0cf2174451b442b8bd617b42f78fbb1f6a3dec31d806719de35e459d803525ae43e4afb42b58ca225b20d9c1b3013611320d9c2cd05aa) (q (ReplayFast.packedGroup 6 0x4b0413b4143a582232c23641178c524b0477141158686122472d410f886e275a06dc4b904c503360fa827a817f10dc12c925704ee0eec1de859f0ec5017e0a1902d048e3daa011d2d11022223440b882b0f8a203c3bf81e3073a158498886fd18a24b14aab8d0122ce008c02f917b0c9e036c3fd886f225220f49ef848f0146059c263811710d2001c31188c480ef013c9a981f325220b2c98a85230a7e02fc0878077184232bc4b18ca30f060d2a03bc10f017e0b2c6ce84f509d24a449a981ed009e01dc15d8479039101de08780bf03e60b2c98a853f0a46367427a84e9009e4a4403b895b16a2324c60c8ca101421a743bf92d11026205c42587b11632299434b81b707d2133203bc10f017e07cc16593150a46367427a879525224d4c0f6804f1b76033403b8251059a2bc203bc77f03c21bf40ad92d10ca64c4c5328817102201dc415888d08f20b5496240cd8dfa0ca406689611236256448689390ef61a740f192d10ca64c4c40b880f049620ac8da8869258a095430a83fd129e0454325425188f230320e4c96112b223e449c8a130d3a1764262417f8c5204561438bc8821f02fc165804f03da239c23c82bb04ed02fe0f982cb262a14fc2918d9d09ea13a43ca929126a607b40278271017e281c47389b7141227fc500898d01fa1dec23c869d0bb227dc70989c90642047c9a0835503920ff42089307021e215442d889710161b14a858d99257a274a087d291256a274c6cc8250817f0b2c13881f3262a14fc2918d9d09ea13a43ca929126a607b402780bf12c2258c48d895912b623e4486877b0d3a17641be8e131266047c9a0811511261b148c88d99126e1fa4118894f021e0ff40e4411592c6256c37e83a3019a214443492c50c460ff40e4894e817f0b2c0f993150a7e148c6ce84f526a607b406681e108f207fc1d180a1017e326c6518a8d1642056c02980790d2e1ea43d5879b0f8204640c08bd106aa4d0205fc0a11b3a13d42749291017e324c6508a8516321a743bd80530bb21a5c3d687a9112e200436293190ce22fbc6cc8b92817f028423c81e103e64c54291815b017e2c2c53f95c300f2014c96340bf8dfa056c05083a303c209c40f993150a46367427a84e90f2a4a4406682cd162e2c7c4608a2b0d3a1dec02985d91c262b4c08f934106aa07241fe92c510aa215c42d88511056225c3d787c70f92229443686c50d9a02fc0bf811522ce187c310866b00ee370c2c241c9886e104c5e48ec3039248d441242cd8c52056cae187bf10a24afc1fe84131792011c14382fc85974d4c0f6804f05960b3416993470a4614fc298848308f232b464f8c7102b644dc1fe8afb16390b4e0f6804f0a620b349a982d3090632b21a5c15b14ca2c82169c2d306964b4460e434b859a0b4c968834b035e2bc21a5c34b05990b4e16682cb08460b4c1a5c483059a327c6db847918e10b4e408888d102e20ac3e2880f2522013c066815b0dfa14bc95f95572b860ff489b847b0ef6120c46b8c1d18e20e741ba8d0108ba1c9c434869b1bf50b3621b804f05a6256c9a98963252225843bd895f03da239c16581f31986174c960913707fa4b1442a885b112e20641668799152220944ac8d9923224da2166c04f12c60b3447342d3809e36dc66142cd809e0b4a165c04f0596257c23b82cc86530e741d18b4685974a449a981ed009e120c23c853116aa31c46568cab074636dc3bd8c9f02b614bc165834b10b61f1c194434b886e4a446558a91192e1a743cc8cad193e14bc37e815b0ef607cc06692bf07fa0d2c457886d0c2a11ac4128d99172e0dec909434b995a327c297815b0f8a0ca6ae18b1c859714bc37e815b03c211e41a982cb06ea194c9888a65102e204403b882b111a4afc16ad16706bd0b369a981ed009e239c4a789631b6e32744ad815b0dfa0b344ac84f51522048491182cb0eba205c271882b0a090b36027895f123618741d1935312c64a444b0877b03da239c066869d10d622cc43488971006203c16642d3a5a224e2166c04f1236257c4b1929112c22b348c882cb1b3224dc98c890c85974b441a941ff809e0aec0ff891a857709c46ce84f509d24a440f6804f057627dc6358a7f18e630344a781e10d3a0b0e2ec88de85771e5494892c1233e0a262de933683ff07cc98a853f0a464d4c0f689b716b22d345a88a3902b618a40298ab32b861efc3e188510f5e4afc7ef869683ab3cac1dc8f3483a71e442be4185932601e451940ff83ee146407e40eb800647ba068c4bf03a902162df8f408103133c9d14055858651d200fd143000703ac0018081003e021415185a9097e17dc1518003010a020400f80eb097e03649bf80d101d601542d681850546000c0428081003e0f9c1f884bf0b520364200836901fe47cc44793810d6e17942de90a4830b0a8c0018085010203ac2d2818501a1015606880eb03a6015404041d385aa1264042800301020a8c0c2c4bf0e3606120a1c249049a3c72075c0eb0102026c16a8c5b07e20f9c3d190a681e323d401a8a6081d7020416a83f507e2432a068c0d101d6020404d82cd07ea3abc3d1908281d70fc404040d181360b34ac6409581b21114213408181360b3404082d51d7a000c151808501b2109c04a82cd0102026c4514081812a000c042809b05aa020407881d301360b5416982cd0006) (ReplayFast.packedGroup 6 0x13d45a784e9009e246c0ea8b4d08f22d5c0118b4b14722acc02985d900fa4a6c41680c0858728e40ffc1e50585008e5ab877b009e246c0ea8b4d014611e421181ed136e07fc5a38af506ea54645aa8795073a4aec9768b510a46008a0ffc1ed136e07dc27a8b4f009e246c0ea8b4d014611e45ab879915862d541ce92bb15662d44291807906fa056c67341f796ae075402791c31b3a2d1c32a863483ab07542748b531b3a013c13f81d509d2470c5a941d596a619745aa81d503ee0dc45a381ff15650ece326864a86e32d5c027891b238628e40a48ab300a617641b88b4b268a52844db837d16b10dc623f801f1da907de0ea81f7168e470c0a48b5714721764027891b00a60ee400f8eb883ef0754182865d16aa2d5c027891b03ca1e0c1d98813112e0c146ce84f5169e1a740fb86cc83ff0dcc1b881fe83ab2d5c22c865d16aa075413b41ff96b242744db41f78bb228e20eac04f12364d1c8ef8a390a460d5455980530bb207fc59f8317045a1f443ea888d1136514c5ac94a1213a02645a581f708fe07520ffcab3268e148c8ef8795009e246cad6838d06fe26dc5ac8b4503c201e43bd8ac90c1207fc5a5465d809e45aa32ac319147102e605c8b7e8a330edc38385188ca701242714501972e1404655464f8ce241e2326c2910f12043a322c7411c521cea19ac159066918d65a38b55169a32d448d46238846052431185b30846188c27982230c5b18b421d84451ff118b678984391e1d188e8bc850380c6019428144379c6a09b2007c437001d188621b896881a710dc06942f5886e0bd20a6c437029904ee21b813a8c3f10dc3f64611886e22f22f0c4370bc1183e21b87588c1710dc34c45df886e177a053c437014d180621b87b28bef10dc35845eb886e1f2a1bcc43706f10d6e21b835a88bf10dc22f4345886e0d122f4c4372151023e21b808e83bb10dc0ee45d1886e2fb22e7c437170d170e21b8be48b6f10dc50a44d7886e135a2dac437200d16c621b91268b2f10dc83042e7886e0b9a2c2c4370ec5160e21b8be28b0310dc92a457f886e30da2b6c4370c1d076621b81d88acf10dc69a40e7886e039a2a4c4371e0d14c621b8ce48a4310dc6204519886e34da260c4370981144e21b92948a0f10dc3984505886e4912281c4372115138e21b91ec89c310dc91f44dd886e4432266c43721c5012621b8048898f10dc89e44c5886e3f420e6c4370399130e21b8d38895710dc281448f886e33b2244c4370a2511ee21b8d2e88ef10dc695446d886e34a222ec4371a4510ae21b865c884f10dc68c4411886e3452200c43719910ff621b911e87f310dc64c43e9886e2f3a01fc437007d0f6e21b876081bf10dc06f43b7886e15b20efc43703bd0ea621b91d0873b1e541afc53f25750d4e21b87890e0e2f3a1a5c04319fd0d1e9d58c148687013ca8142c788660b6400183c2852f28b45198a29158628d206dc4bb01b5069e5cb8b9115862e22035c04f00d632cc68e406b809e32cc03540e380164482035c437009e27f403586850cfe37543f8406b9eba01aa04ec0e3064a1aa414b8d1d0d0a497c32d888113fa13dc96783a9013a1ff413b40e3834e497c07182c727e60034908429f8ffa128a0d3c09d0ffa0c94354804f034e0a5e163914281c70a5c04e87fd064a1aa402781a7110202743fe86a9009e491c0714297a4be0a5c16395c081c72bdc140409d858e220404e879301c60d0c6628295053e09848d588d922e253521a1c1f10f26047c440925f0cc60d1c12f8342853f10dc0f8879311020c94662829504c246ac53b876281c710dc04e81f10f26047c440925f064a0cec91481df052a141a04ec0e3023e220492f83250d520a7c02b82972452418c8fa809d248e0eda04ec5c30e721a146fc84e11baa0274226429f886e0b1c08f888124be0c94027839507261e1c2a881e7053e0744022834b0ece0d7c69483632a1d0d2e21b87870d52331414a826b0e7613743168a0b09550a7e21b8787186e0d1ca6e40e3886e0b1c08f888124be0c941a9865b28ea038c36f829f03e2370412f834324521d8a1a1c1f124be36844cd429fa4be196c163804f053e1b8c19286a9009e015c8318f490501038e16383250d52038c4fe858d0739038e21b82c724be0d4c32d9475009e1b741a581f106864654071915511210d2e92f83530cb60b1c02783db053f0e541c9829f1b421ce41a543db8d520d4c36e88810b7e497c32d804f0b56166c2f4828086a70b1c19286a9076e0d4c6f586f50f0e0e721dbc2c7064a1aa441a8d47073b418c1b2c05707290d4e44082c7023e497c19286a9009e1ba41a980e306be0b4c130827a86bf10dc93b901286a71ba416388810686491c21b82c724be1aa40278cc5067a0e541c98d290e620d2e0f38634868722042df811f24be0c940f88d650a0e09841a38cc4858f047c35482c725fa1ff2163c4370d523fdc41f888124be0c9402784a30f1e0b1ca2082c9157e490437992671aba17746fa919d093e1ddc67285210aae11546ed42c7858e497a045c9cf01fa2bbc0454329930e1f3217ec2a90fba0acc84d42a985520aac13142d598c200d471042d3886e191c77b42cd850619a40e442cb886e079c82342bb890611dc49f425583e644ca128c4370fd5049615984450e3604920fac24d239d072600182e082cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3a40108d4881d3349401285611b5611140748daf097605dc9dc40e981d236c407783f31b2103be6d580e91b620f946ca800101de367c69284450cb2158c04084cf01da4e642ba845118a615bc2b8851281d300040778d9f1a4a36ac22285a70cb200942d580e9096e36443718d630e2e1cb4399873907d2355c2cd8175049a15ec3768d6f0bfa369a074c0010b5603bc6cf8d251b5611142d386590aca15840f68da711424e6428480e9236e311c2078db91862166c30085bd09c903be69284af091a210441088991b5501861f485e48043474c000c1fb1b36349400084bf049d000613f81fb1a4a36ac6cd8561006201840108d9f09160dac0008d492bbe369a010ccf9004216940778199079a207489481d5069a369a0ccc031085a0f12077c173033a06846a48d570e3619ec6ad866501de172c71888db189e10b46d3406183f63494018827f1b3636ac2d2856106ba35241b58d9f06e205cc0cc818f034200fc6ab871b0cf6356c077801904ae019c6d38d6f085a0924030437180620dc48a8881d225207541e2d29f1b4d0dc6211842d1b4e033c797436b804e00c42b0848b1abe20f400084231112369c82d8069230e355a1aec1fb06ba349213fcd9b1b5616940fd8d251b5e09fc220853910be20841e691510042352467c835d819e066a13fcd9b03f6349425e824f9a920906027819a83f7366c6d581fb1b5e1c6412041fb9b3636ac0fd827f1b3e0d746c880750ac2158c25f824f0a12344c64941fb9b3636ac13f8d9f06ba36442d285651a9203941618d57049a1c6c88b8da711b6335c6ad84cf088a0aac15a81fb1add0d761fa83e319f2125c6ca42c381ca4bca13fc025088a357a0bbc82102ee14ea127cd251b4e16a425f81ec848315843a58443097221720f6c42f080e20bc6c041d5885a10120c4c06d0c3d00e67ee93ab182a16ac9a780390c15057e2d5939c817b0f7423283fc81733ea4251408d88b2057c0f6813503ce013c0c4845903da02e427c909d0482075405e83cb08b20904279808d09f20b42120c459011a164a0afc08d08b213e42f3815e83ab193404684a2817b1a4428f8e06811b023405e8472826f428c05d40bd88b213e48b98795011a42747ee93ab017a04dc09a8bab0e2a07061f49336826f116427c8fdd009e070408d80bb026e11ec5d592a68383116427c810b8b5a492a05ec0bd27f2007c6e2408d8f2a45cc05c845909f207b404686291792467c2388fdd1d0102363ca932d231e116405e82710f2a4cb484e84f909ea45cc127810b011a191c0afc0b91bed0236138864b1fba4eac38a83b71bca1ad446c91ab0119042e05e845903da013c63f8a3f026e1842046c04f11b2268404640b988b213d484e81e70216150c2b7815f017215b428286312bd211640f681e709ea042c2b7909d0a864b3c0af818d9b521fc205cc459021613d4967854303da079c84e856f02be36a405e84f9009e07440b18583008602e46c985d108c6162446c83c5271102e605e81cf03ce1164085856f09ea42742a181630b06010c0a5830503da4b3c0af8da9031e07442e184f908263d340ed88d919ea4cb4a36843f05ca02e20afc36b07ae10440b191e48217057c05e845909ea07b40f3804f021604d40218d71280a163c12081a5031300a42cb415f849e4d1c05e845909ea13e484e81ed03ce0c140af81ab034a2e3445481d108ee06249e88ca682bf116409b830503ce15f43af875d0ef2093c9a384f5259e02f427c909d03da013c03a827f0026130c023816302ca063423b835d226236a48818595276e057c5798ca703920b0c0e081d50312028423f865486bb116413f804709ea079c261818d026e15f43ae9347259e02f427c909d07ae1644346815f039230ca13fc45909ea07b41ec83dd0b1e090422c84f507b204dc0f3824f268e013c72581de831313d427c804f19d20dc2085c1e70afa1d6c05e845909ea07b40a58dc524820474a2c89771d8a163c2c89059011e14748d240bd88b213d427c84e9213a07b40f3804f021604fc0a081090d2209fc0c5818702c605840c4816523be1174967857d11521d7428f835d1bfa02f44a1445d88b2050413f818923be058c0c3818b03da04fc08584f9213a22a4330427f83da11640848103028204fc08584f509f242740f38e011aa609fc2a1819f033a15bc8ef836b0cba11746ef845f00da4b0c7a686618d22147c1ae8f2888bb1a440088049083602ec7a6851f18b616b422e465d88b2050413f819d020604247008d5303da427427c810b027e067c8ef854326621a447a6851f125a417213fc04f08b2040c0848e011b1a4d1c127827e8cab07943f1464d8f324cb231ac029031e100222cc04f1b3a341a1bed1d706f10dc66228c03189a312c4a084ef0a590b0e1618b7286d7130c1ec42c39842305c60c8be1100a2ee2011c023009e246c1618305065a0cac5a38b3f03ca0dc41d7836b15650dc61b8804f12360b0c51c830506fa2d546ce8b5286fb204c3e980530bae08b21b8c37100450b0e01182c306e313e45a942c3804609dc3c9810127f21be450787b683ef456c69d810080472d4c5ab81f709ea2d3c34e8023168e013c48d84e90585008e027891b00462d6484e89b703c207dc27a8b4f09d207545a680a308f22d5ca508b4b00f6030c51c87ad00a617647ba402383ee) (ReplayFast.packedGroup 6 0x7142f4408f838e023a17dc28b05f50bde70582f7071d14ee2068ec28a7307843fb4533893a15ca295d2cf017504de92681f104e21ae48c781368a3b0ee4798407f80fe24245828aff161e2c1a03fc07900fe24c44a5831120ed029600b804f04f6578c0528079123224d44a687e9127d02964848acf155e2bfca54805303c2220c98080a480ff01e44a48605129901f603e891500fe23aa055c0ab160d144e2998aa10a561e6428992b71329144e55081730a2614745524513954214aca508aa9146a4d1c29f8a9d035e144a295c52b094514b663e86408a572a842968995213a2aa49a28a7b14da00d447f81e5146a18241b9852b22e62a72296c1730a5a14ce53d83cb151514b6550851d932a2a2c01a88ff0a3a0e749a98d9d153a2aa427a815b152a1f8442d87c72b8628d228ec52915420e7454e4513809e23fa194c329125913961dc8f1688e706ac23944e183ee12dc17044c98d5e294452044bd83c607944704497805a51ca245c64701dd00666a98019091644c2246c0bb0b7e18e40808eab1d4210e42468e790bde467471f802524c64e9c1f083c91d3a3384751448dabf20f8474e448b80e2077a239c533002d0aee15d8c3f08f22522236c62b0c52529a01fc0110012206c0679451007d11ae3c1878115f108963bf8c85188508268b2820923de007c1124087810e510a22fca4f2ad211c222ec04f12a5110e3198d2c8853043c84644138dbe1ccc6b14411809e5102149c11d21410546203804f02a20a4c2004407805a00cc0a841038ffa38e4080804f084a179c3db40c78242031c2724047899e50342869377008e3802072c0e50cb2040a202c5bd28b101f603d807d01f90fd6468952087e724ec4f143e983ee1e7c82b43e39b52096461443db8d2252d413142c5858a550a1e6c977246106a637486d703510f162418c6681db03b4a65438f876e0cf42364371a8ee11e4588435d9a1611aa17fc4511e9a005a177d1771a8608d2170cf9505c20fc472c42e187de4fe47cd42cf809e37ba165c19d0ab9086610c84e116f60b3a162c3f11d9101362e4804d098d0a561db850f23c5091601a819b23de1af4170420d801200445ee8dfc83ff2d8c1ae4017848a0a541628989059627b434e803511ca07fc4ee80530bb208344f58017225626ec33987d90d95005e12289eb052a0b144c482cb13da1a7401a88e500a6176410689f50fb2005a162c2cb13da13bc14a4245859627b414a8245052a1adc4c48b5d13e2083416589ed0d3a40e444f881905de0b144ee42ef841a34841b8424589da27aa106c245138e08344f882ef13ba0bfc4f74245852a0c444c4420d85de27741828295041a38e475b8989062e0b044dd420d85964b3c10682ef13ba1e5c14a89ed0d3a07c44c4827113de0c5c4da89bb22562fac4fa89d10ef61bfc87b89e92ba209142ad42ef85de0a52165c2cb16be27ba165c295058a0b2a1b8c04f11c90dae7048452867f0a0c67542ffa52227cc31c82c5858a0bfc4f742c593e2174c35b833f13e2174c02788e50642271c4c4869f00a61f642e982c520710cfe02788e513e2120c2f3906485ff27c42e9804f11ca120c18291df06aa262407e8311062e271c4dd8beb225627444fa86ff1c5e21f44468cfd0cde27aa165c2cb13b90a5614a89f2859727bc27a8d9d05960bbe18c8988859727c402788e5090614b4162c4f113d50a5694889ee8527071462c41c382b2070a122cec30a1e14442c24239a26e08e40398379242a0cfc3b8414f83e2047c6aa4111852a0bba081c0330b5e0b7c4b981030221031e0278121235e480c0a7804322aa031a11ec01105250856379912f0d520b3a0f4c3f507e63baa0d4c3b70e16159a0cecbbd0aad065617692c30121064e17c81de804300a4010410f806a1b8c1e4915506c60d1c31385bb0b7a0d4c0a286fb13c23004046802d02e21002069c0d308da005408780e683171d0c13d4187858a4cea0a6c65b058a1a4a087c25b04790426027908082071a4c066c67f0d0a033408180cd071e1cbc1a687870d0e043c80d84a28207375424240d384ba541a066c05706e21e1c34386850cfe2f6c06680d3059606ac3968e9b009e079c83e8f3d18ba15fc0b086d30c1e0bfc122876f0235034e06683710cfe1a143c380d3009e0424081872d076e3754786410383ce2f6c3c3873f029a10a40d48705254e085413b40d386e21a143b2876d0da6381499781950316040c08480d313aa04bc2db40cd86e203340ce932f0326061c5ed81e9007e132413b41e982021b8c1b540cd879a20e41b88bdb07c60f141b880350cfe1a143c380cd0202375436983b707b61cb410a81e8879b0f141b88bdb0cfe1a141e683e3006a03346ea8f5287c723b45608280879b0f141b880cf17b60f342a8913b02350f36067802922f24ebc0318132878b0dc433f86850d0e1e1c9c38d7900ce37542c787050c1e0534080855122f10dc636a86e506d72b04035412f825e04b409881008003000489641c38002070a1aec0010f750d3639a872f076d0b2e3ff873912ed09fe9d789e0821f19dc087426b9222120c599425784d61612127c049043907ee08f82ca83db312423f895c83ab013c48841a195ea06e4532419986e638620bbc3b90ff903be2d584270b3500862818096800300042d7919b004103a604691708043)) (q (ReplayFast.packedGroup 6 0x2a7a091ccd908110466051811906aa0ddc5fc8a4682332a24948851302e6013c47e8185014607e40f08119154e1dec29a866f02d215a454d8a611b32291c34880f504c652ac53c853f025e42542338f6482332a24a5083cb14f103e627a8fa481a3013c01e828101a2013c6fb87b7028a00b420084110292201c8aa803d0042048c80d88bb01f218a4312885902321f3207cc03d1bee1edc0a488070822406c45d864b0f2a294a068d18f1bed00f63db8df7009e04fc12a814504fa201c0c58dd7004200b4208823908023a0c1e1875d117600f4558824d1a9e075c78780d11ea900f6010827d100e062c0278df70f6e375c09f825504723a0c71c8411028a0f0c3ae88bb0ebe00b402d803d08e21ff46a0840100fe04d41b191550d9e3d54279817501f2430414581331ae50a2e17f80170a2a0c1a13ec7b7029237da0c5c18b0f2e0c140458021009e1edc6fb802d028a45542008207233e162442c82d483170c1403f804f0315095666a8f9c83173ccc4a940218112013c6fb87b70042140c0148093028a0d8c41c8635080211340b18165242a09ec6c6818b086d08e602787b71bee00b42088d5112e2051469d918f22aa033c02d84011c0e373c2c4803d2566046c1de837f04aa467c11c4255831608e642c8c1f02330ba445440598b5601642fb811883c71e4cae941bd8486363a099c02d04f6363469d85890136113c0f58d77026627046bc41b7a7f200b402d80431c0d057e0ef85fb12e90466371868d02bd044e1eb83d90b223842062c65105561c6c4bf40a9818a468a051c1e3164e013c4898b1d01462ccc046929101fa2ce434e84ed036e2cec3bd811306e236dc59786fd14b62b8c33a8355023202a20dbcb330146013c489935308fe2c12051c0a301fa023459940a38146044e58283cb1639028e0518b3b26a62cca051cb33163a078c593811301462be49688813102e212c41587e1165e14fc6db8bd71622523459c40a3a5222ce4051835506f604665fc8ac681472c740f18b2709d6044c02789130d3a296c5978db71622511405183d11092213444688370ad61d3c230411383e62c74027891303c62c9c0de8113036e046456c809d16721a74276823915f21e649a0835514b60d7c59742398ef614d40f0837525a221845338817060a03cc3d88b8e83c72c745998a9103c64a4459c41e395f2013c489808d01fa07841228b3b015214d4968866f1026205c4078811044a1fe43e28801111a2cbc0f18239158e0e6c07a8315067e0ada11ccaf9048a023407e8b3b25a2205c3e2880f1002204444681e304aa0c14187823884ab2be42358245011a03f459d92d110222234027891303c214d4054866f0e4a1d3427893be848b13d46934239a94a2b620f1c0fd167614d457c877f0152078c57383970dfe318c57293510e4a03cc1668ac683ff0eec13e41c389920d3a055c495015501fe8e184f909ea023402791df011607e49a381ff0132070c028918f12e200b420893f91a761004a2f838d04f63adc2c492c11b263d3417f82bb087e0c3403f8f5483ff4d1c29f808d009e477c0fc81c3231e00b48aa836309ce10020e1d1c309ea070c82a808b1fdd070e8e184f5009e022c13d813ba3be03c60fc8799014b08e4960408ba386477c13881f9047e0b041bf838d071602246a886b9006a03c427a81c3005a104469d813b22aa0d8c20085890b16489c0b893f928be188c63d839d2bc60294ae6808b1e8503c68ef827103f208fc160837f071a0e2c35c835509d213d427c851301e2070e05d825504e503c601a8639005a4fe409d915506c6578c2008245051605c41ce80f111f2008c5468a5f0be229ca078c3c7094a03c433789011476296454b8a6303c20e8c050811902b207fa078c3c7094a070c478890114ae03c20e1c1e1051a29f451d8a59152e298c23f83a3014204640e1428d83c21dec2b483cb14b90a2e01a80fd11de28ac51b8a231442078429a877b0cde0e741e38568848b23744c0898f130616644c5423fa31e31bc05d41cf8632175468f83a10ea611a20e2c04f038a073c253924082a30e4c0a8839a841b1f4c116419b85520ab408a40ed81da30020bcc2ab0569054691786fa81a30f947908ef901a23d12045c277077600b400185cd006a578c6d291550802054418183a709f215241ce8eff083a3d3453985d91899022601a8031007e025c0319437086247bc001808b18ea466c08d858703f6087201fc1792336162c2c38035033647bc01f86bd039218ac0458089000631d48ce803120364bec12280bb047e559c1068cf705410836106828c848b466c2c4803103ce10041a58635032f059426d4179811647bc0018c7504ed00fe8f7808b032e00c401a94510112000c63a919b04ee161c0bc80bb007e016a0bcc25f0092131a045d1ef000600c401a942f0126022c138919b02f2455405d408ba33a371c8f7919d088600c401a809300c650bc8a091ef00064674122919b04ee046c2c3821d0516022c61e958c8a8716b400f884e8533009414c42518eca09421a4c5310691101e0018406847b002411e446d803e0af21a2c1c50b3d075e0e88344838f07440e3408f83ae023a1d5c03508d9020e12480828533092c14c41bb851606ea1c7c5ab0c1509463ae85de8277047c1d5402f805e04ea067c0cf04a10d160e28344838f) (q (ReplayFast.packedGroup 6 0x1b2463680bd1d5e006c0a081ad1e9a0d6404680ed20f902f6077818b18da1e24711813d025e052432384c11fba006c0a08147017a155483e84d304ed02f62de909d017a05a49ba41ad9b263a0423d418b827a191c26085070b764cda09ec0ef2b961d02077c12f0c8e13047ee81830f120e3c2d580ef00c20d4c2de872f0762191c7ee80ef0b7a16ac1ae92bb05aa06147a68cd3027a11ca0c2c1411e9a11ca097c45708a200d432384c10a8a0614097864709820a220c2cfdd08422844008806d22aa488423d8cd2815b02b428341838b2216542c584cd275500e639c8038801f07cc27a800e82bf0424140415b8c3618da084d2910212015c5f8809d17962a1c08480572b6a027413d815b172a0cb466c80572b6a02740f88309050a463c6e281dd205d0426501827b252204240af8ca882d3004c2da415f865a02749488bf702b644ac5438bcb02be033c2eb914320c9057e1848b9482134a440848a8682b708843444109819e257458d81e10c0a01e43fb40cf819e056c0eb40cf994a4a4406785010d22179c16881b121a5033e02781ed194a0614655803702120c440b48a05009e257c1938bf9014601e42f382d100a63aa4067851c82132f34027895f02d228140af8b1d00f2329431e8169140a2fac5f98159021232b41b481b70315057e5e6831d030a32ac0848cad0ef605a4502804f12be30741ba92d1102e1f140d6815f267e060c0dc80f325a6329402884d882bf05a4502804f02bd06b60b48a05183a4b4440b87b1006e013c4af85370a5e329404c8c9f1b6e22b46384185a52232920adc169140a06b40ad8185013107b66128c1c83af30740278c24836f32940d8c04f12be01dc23f809882b7056c04c81ada94232920adc0a3194a148c8958b9706ee013c4af807b0a82327c0ad847f0317013c4af81e103021f0c3d780c100a600da0c2d12b172e32940c28037009e257c0468bd7140a0b446558053062e32c410687ac830b013c23f895e82d30234652415f92be01e458e414599b248c209ac7450e9e190a089c4cf022504be960801b04ed048638b83da81f7192424540cd819a2fec14040cd819a03de24786d70db20af2066c0cd2bda18ac24283888133312404c830501ee01fc601409981ee300c539804f1282014c07d809900360cb459b822d18921f5c04687b101fe030204cc0fb14e6013c4a0805301ee300c0908c4b0bae04bc04691df013203fc28e93f91c7d04be3a393f91d41048607b8c030116312207dc04f128203dc60181ed0906312c07cc01b011503de07c8a73009e25040298b0101ee31343c188450242312207cc3ad04ee013c4a08479187244dc96080b7050207b43ca862b01f2442c967812b0d660d240f981de81f30eb413b804f128211e461c9137258202dc14081ed0f2a18ac08d8da9242a05bc8c681f30ee103de9488c48817b07cc27a9360811f492c90f878f051e3744662408184be3704127404b898602f200dc3270036080a022c217008a117a00dc09b04e20c840048217001a0ee43cb8327065a013c0448543040a102c88d91650b160a7402580810036017e0c2805f1e7d006e117800d040a162c14e91652236102c00482170036023c1048e3b01ae03dc2ec902881ef091c19993ff1e09035e80282471e49023e2af8e23094203e2040c2050b12459488d840b0a8602040cd808f0a262254339922b0046297c17e82312001023e205911b033645941048e3b05663e42025c00d040a162c14e85430012085c0258081010e066c71184a1011e144c6658b1e811f19cc51595a30bb23faa040c7dd055207ba025c22f143e012c2a785d91ce901660bf95e2800b01643de80fb097e009c9e480051a9e1f7202cc7bd01f6009c9e48005095e016474883f12075016601387bd279204bc07d84b7095e03dc06b8005097e1f7404781b10b5e278428593a30cb2020420984d1076e374402c8132811f4124749904501020f9c81a4005800a16bc1648204800b1ef407d84b7097e03cc002808f005a44645fe83ef2195023e25f846d0fc900163de80fb028a001425784bf1dbe0fc48624005828a009c3de80f7000a03ec09787a70cca127c04784cf026a551c25f919d02d203cc0af416981e63ba485683eb190d057e04491ef0a1a13140af4135893e133c25f91dd093e133c25f813502d209bc1268f28830b017c2ce41698b4228620afd2e1050104d624f84cf097e04d4991842f097e42f446d8f26826b04d48ee41458f7a03ec25f81b6826b1114991413382663a3474a413387ce0fdc81b412f897603ea090c08d002d046666c8c2c81f3290c17283f71cc500de01b8993011a2a7a01bca9f006e29840ac81210a262a2402788fd023229ac3c180f9153614a45328a3281f3048408c851314d600dc530804f11fa2a2407c8aa70a6a360c18588b081f31e2c0d6403781f22a4c09085130d3a2a24276804f11fa078401b8a470ce62a7c08c8a6b06da0c549ea4037953e042455380f915260484289869d151213b40f9811914d621841ba83050c5e296c08f8ff505f62a6c3b285c702de00da090d291153d03e654f9291153e046453584f503e60484289812f060a0c543178da5148e03e47fb86b30926453411e810d1b7a057a097c04f11fa078454f811914d604bc5538a890a6a19bc1ba84810e9a13c49ea412f848a) (ReplayFast.packedGroup 6 0x2240d28161003600d43c4919f041211540378a1086cb0e44001830d99b2006c0f3830d072a058c07581a4861b33640d5c0890355087e62d8997095a087a0f2c30d03ca0d92158c2b103650aee1ba82ba85ef098417b43d79e46307c7b443d5985211721e9d13703b5011688580448317062c1f38ec083071e4c0c143d1863a088a057c0af24250f3601685e721a50f267a6939911510f1e6c986031c010ec628493d70b2a364c7408e00815302a421d91a285130c9c03f41e583ca0a221d3d09d0b810e8e6ea826c869f0d3c581419988fe11f414c404f809e06621d0c04f12410e3e027897a86ef013c1ef4375809e2552084c04f0211033602780cc83ff013c0ff4371809e12f21b6c04f255901f6027807c86cb013c1f942ef809e0bba11dc04f04750d8e027863481ff013c07f426b809e09aa1afc04f1c310aee02782ba84cb013c132435d809e3d7a1a9c04f1c390d3e027843c869b013c4a3434b809e23ea19fc04f11c50cbe027942e863f013c8aa4315809e57da187c04f229d0c36027893a8617013c87a4309809e255a04bc04f012d024e0278092860f013c4914303809e24ba17fc04f12390bb6027892485d3013c49442e3809e23ca168c04f12190b360278916857b013c48142b7809e245215ac04f12090aae02789068553013c48542a1809e25e214ec04f12950a66027892a851f013c4ae428d809e247a145c04f11c10a2602788e8850b013c4be4281809e242213fc04f124d09f632888b51afd09ee2f380d0830702d437c411580ee033c23e8098807b01049fc804f084a00f425140f7ab1a045405a81832285021607b8084822b09d40c480b5022a3aec75884391d7a454440e883d0b5a081c23680091d5e16f49bb83dd063e3aca137c04f1571098e12987f0847328342954137803638e48958136844f006c1974223823e01040a240c783e213dc35380c6829b0534641910682f309240bc41fb81aa06cc60f8c5a83af17cc8334189ab1a013c11c41558132236c22840d3888a026201ac03501a5041e7c08f0304963f82069c0cd06c9026e19c80d280834fe4020408785aa00b2030c02d233e0b52010d29100420184016803501364eac1b18d9d027e13d401c82e1244e021c837809880431e5401a810722aa0e740aa80211ae9055608380351b3a13d49489155268a022c7ee83d52506059c4ed410780c2022c9488d9d0f9a13d461193f901a1026e3ca808b1f51018601a8d9d00c218a424b4061884600d40308503011a5522030c423005a1e547a683d30312107429088b91b92162436b8060810f0e7403b8da50a6500a60eb8a8e804300a4a2f8020805b022412a802d008300d411c402d8082095401680bb149e0342020c0030082026c102906b1dad0106205911b046211140128255000600b431c91650536026c558826303623b2a016c25504de00b404d840b0006233c3158d2d07ee041c043402d84aa18ac69688cf04e208c40aa84450b6600b486a900d0b5e474c6b184a9276e4b7c16b402d84aa05542d98231088a09bc46780350a2601f411182270c5a00b492e804104be07ea0aac26f04aa08c40aa8253006a18e41fb80d1084a02ec76b83ed294628bc11a426f84aa0e1c467827104a600d431c823121a213cc13780d1084a3b5405d83ed203e092c14c8053146109be001911b081608141978fc521a60b8c8a8881d103e448c3f78871046a35fc8ba901f207e2adc8434087810e3b62131cf7d204604948084255803e16b40e585bf24b202742f24247809e0d8a11ed3490bc108c60278231293208e621280d08463007c9fc8e47016a3d641188f4f0b5a081c236800926ee3042118cf2b06c23bf42d484b10d6e0a24608422d8dfe15aa114c2fb0b69085e96783dd0b8a22ea106ccd90799082666c8b8c833325ec0cc8e2483df013c200415f809e057a022d2c1008907b60f384dd0ad9077623784fb03ed075e25f84ad1f7d06e665b8114836f1d7426885808363316c25f81b28317427c25690a682ab05542d385a3016a43420c2c24d01ad02461768163012104be755812f1c7d060e1b081c882d3174c2eb8512820f041c72341479fda527c73882231da9000635d86bf0d860002092c4bf0249041e04d800322363b5c99d82051cc209341258ed91d6239fc55b8e8f012b0ab404a40fb888a1d22065cce3019503be2988450816b007c01c82bc816338040828170807302c437183470072113422b8069085202c437185ab0bce37fc427801b01f609da058c6e31bce1b8c05883c90b7216ec1a6868c816303bc1e485b90dc63f742c8860119b206ac05890b7079216ec11486e30d1a42745e3827f180102c61e485b90dc63f742c88601045216ac5ec80b1016a44ec0838bd281df0f24371868d0dc6051c2f383c90dc616e47ee85910c0216ec32483530a324aec07783c90b721b8c7ee85910c0216ec11482d5180206149d489e0828f0f242c886e31fba08a42d585e718160d4c1d840ef879216fc077413da68e1ce48ef412f889239e208dc48d211a040207bc6a9243d02f607b80bc815b152c05640bd8216467405e40fb86d63f743c485ab01f60e3c114806106a611349608c8a821f16f401a827707ea046a05ec0bd27f202ea077c10f017503b67048676817b11b40a480ef025e191c2608fdd03061e2409e818b1c46)))) (q (q (ReplayFast.packedGroup 6 0x16e08f800f0295012e025803d11b101568b0812b0d66015419e86631c2e173c36d4055a2c204ac35983b704ae3cb419d87f48097277c007809d09f607c48ca810300560c7c02d81ef04d237f4093865f00a9010e96781f1023e22ec75b8c2302a61d74128865f00aa0f0a01cc77b0baa00e43a9874f2b8e1b1a01cc77b0c8621fc43e8897111a02ba007c04b007200bc0a0804324461d7c6698e6f1e9a003c143404b805e050402181f32522575c6698e6f0b7a3f746c9804a807300bc001929100c2147c0309291007200bc0a080430d22179c3f24061805e05046934039805e05046ce402f80864c2401780bb259e0d846fb402f80864c240f9802f0526054a017d29100f2010c98481f3005e03a401c92bb03a61e2c454851f058a4dd462d403980f203a49488043261201ec01c8115019a01840cc847d08fe19cc14240cd819a01860308291192a402a066c0b10ce60f1414e40b1851a120c5c140619e324dd416240398ade01e4074802f2522010c984823101620ec401c85410a1e1a441ad818b01a6522a01cc02f046201e40748043261200e403091a3088a4dd4a3c4039811a156c03c80e900864c2401c80cd07ba42e4070807102e102c6017807901d24a44021930903e641640e880b10a823d34066c04326125034948807903e6026401c85050ada325410f40b18d223d1c28f82c50ada316a03dc07901d200bc948804326120aec1ec807b1e8e00e42a086910a3e0b1201cc09900864c24a0680d10072062a03dc07901d24a440219309041e3804036841d0b1e3f74805407980864c240f9808d021a041422c84f9026201e42b7836100f60f1c2c785950a621ad40588ffb1bed02c62c785f520321054967822880f70d84021807b2bc604946fb407b88b200bc7a6836108b2010c03f91d300f602640ed913701a2044c10f407b87a60aea03cc45909f207cc03c93150bcd01e603d8459005e010c03c82dd11520ae404c40798162163c2c3807908b204c427c804326122fe406892cf0b8a214c16b83cb065102c616c80b0817b12cc79d80988163010c6fb8bf900f601e422c802f026213e4082810d00864c240f9808d05ce4b3c1ee81d1002202f405882fb11521f3205ed35d11520d64ac6407b80f21164017813109f204140868043261207cc24e81ab245a16442c585e505b22fe46fb82e7259e14547a5832880f3116427c8043261201e491685910b161794752407988b200bc360809905be0572021c1f3005607bc09f80792445006680c8043003101e63c581f3011a15e42ad802b02da010c9488d9d04f501662c2865324663702010c1490041009e2518b79011a26e40f9807916fa0bfc0138b712bc63674948802d262a0d849d580b509ea08bc23f8b7500b22dcc5b7840d273204842258b771dfe05d452d4027804e0bfa03ccb7901120bfc9a9808d16de26e403d847f046100ee3488789007604e408c80df07560eca01dc1010d2204dc3c480391f51009e23c802c800f0334076823f000e26fc3c3823b00d60334322852303ca08b41aa80271752022405e82e916f201e44438817075e0c1402095d30472483a013c2e916f21e140d0400781da04dc1ae822d070608fc06684e906aa01ac4df82e9118e2da45228ba903c201e40ac80530bae1fdc28b80c101e61eb43d487ab0f62209c3e988010f8222141fd8181026a009c06d93b9066e0cd440e823301b208ac01d8006847f03b4562423b86ba08ec05e919e81db08fc116838d04ee18ac076423f845a0e34251422d80d6540411680ed053d08b63fe806b227e1c143818525094503b61b58d2c80d702d4076823f01da08b478a806a847f1b54035422d8d0e4492076c67f0d0a37440768d2c83cf079c046957a841308fc3f84125824a021a0f6c2ad04f907361b4822c837300f42a141b799b23cf2063c32d018d06ae3b681b6801f0234007411b803e046a0cdc669033500be66c802e834b006ca36419199b241f20b2c01b1c71049601086568097012c0e640a981161fc2053c24d0249024666c8a2480c313cc1fb80a8809f316c0d982b32b1900d60278035070a0c74046806f010e006c1574035811a01bc0308035009e06440f38227014e3702037c1650122018401a804f0322079c113806f1b810596048804f063a0e14110829a8123000c01a85470aa2018402783550a46006c182808d012200b2053c08700df02dc14d4061809e006c02b832b019a0e52027c035009e1e3c04681e719b201bc1b193f9063e41f403081651ae901be016804f0656033400d808d00de08ec1af838f06de0fc407b406f8f1e33646608629233e11c437791fd03d9013e001803f806a336400d8305011a079c03785510a8e00fc02792751d360d5c2918305005a4684048404f8a8e1544291808d089600b45e4804f012308ec1b6835f06162c941c7403f80de00fc113803500de15443488cd903ce41f49858e9b006a154466c801b0122151c04681ab0372029c0a4828f034a2a1a053c11f19b247f40218b5b014d06ae250858b0409069602980f680df006c954806f0349029e0f3896709be0f742c880a6834b336474d907d011a021c01a872b19b241f404680870c5200d47ee8d2d27c5058617e958c80df02340438035003632fc2d8403599b206ac00f808d06ca0c343c4806119b2079c00f8365061a) (ReplayFast.packedGroup 6 0xf411b80d506665632023cc090956490a01ac02f006a1554399873900063584010403580d64d2439c8d93234a00bc0c88554805f00bc09e8020805f007c2a585410e5a1ccc22c8571005e1a2c3418035083602e4016831b07c5006e00d80468163006c05840d980360662069c01b07a9033e00d83a08197006c06540cd80360422064c01b019d02fe00d815e806f006c01b40ab803602aa05dc01b03fd028e00d80a28167006c0d340af80360a5a056c01b04d5029e00d87de811f006c064408b80361b3a044c01b06b9021e00d8352810b006c21f40838036153203dc01b0bc501e600d826680ef006c904407180361172037c01b04f101b600d830880c3006c14c405b80362e7a02ac01b1751011600d8bb08083006c667403f80362e0a01dc01b174900d600d93eb00da01c40ef811107461fc2017c01b0e6615042a5806b08b215c439693491b26106474081df02220632016c01b0fe10086251801b84aa00f400d80350176442c022827304e200842ff8944804300d400d80bb22160fb40448c8c803700ec00d8021007e0f4401a8e7d005a00bc1808a4f037e2734165402f806a0084022801b07a20774359802f01124ce41ff8128807f00b401a8045004200bc0ee9161176e1acc21a92030a76551a016c045004200fc09b8789233e020c016403f806a088c0208035007e308c0684041807e00d4022802105e500fe01d8035176e0084017803f060206fc0ce403f804202244fc930c807700bc0448456806b000c00dc02f007601bc00d8045044e00d4178803f008218ac6ee404180760a6c01f403b806a00fc0228021008200ec3cb813703e209c410c805509f500ee13b803f007a01840208035008a00bc31580bf07260e6c01d8151015a016a01dc7090076061c9344061808a01840cf81e6808301040804035807a02ec00f803f006a006c6d9839a807f01140dc816526760e2403b8045004200fc4218188803b3c7c00e900080ef4bec01e80bb07da4cec104838904e20654ac6405b808a089c01e9149017501160228177008202ec022804100b609c408086d7010a4b5400982d300b6011413892d50ffa487c2ee85db2b6a2fac047870b0776076202dc04504e201043c780bb00b60852022c0451f790186017804100f50116323846d27f21bbc05d85db0bba114c38586d715ee1bbc1b5808927f20114017806121e636b400889650d01018636b878f005e0224077404582ce18a43c7802f233e0224228840f1bea10ac02292e9242a1bbc26f810e808b02243c7802f233e4fe42ee85db0c5201841b5845301661c2c22880bb081e045c02290f3080a1242030c78f005e467c05a85dd1fb2100c207817e804300bc0169353252201849d58077073a367427a834700420d8424d92b880c31e5407c8fa88097109c11e822d2b8100be030802f003609dc0259137010d0186017801b0f2a3ea400f802e80b709cc10482c91aa20c8a017c04b00c23b0c043808b0f2a00f4017805b248207cc2f580b880c300f405d404b807a01e405d8079007a012c030910b005a016c1a74061814e045c03040a7814e018203cc06100f2029eaf1804b069e00b203cc04b005a01e4948834e80f300b4025834f1fba1e546ce92bb035a143c0e0406180960184016404b80964bfc053800b0022081c88c8587007a000c03c80ba814f012c97f80032a4e10742c482070396101c05780a7249502be2c78589040e002400181cb00f3086c1c38086809702bc314803d0096000c00f82050406467c696858900161e5c20f803509ca154cac6404b807a18a405781010176011402580c520364becaf18d2d04ee4b041099459019a01e41cb907b031103369608045009606ec10282030b12002c20f940302de2efc96640c5814e06e2057c6131812485446593eb08ca05bc01e80af04b202ea057c03d003e11ec73740a78b7e44642d6800b0351026e815824b21dd020e1b680830695024e048809281070c641af407b806a01e4828820c80b707cc02d4079806a0512024c2650092064c8474061a9520a0423a82a8808f179c0c440259d5600940308eac804b011c75384b9004901868e9807a804b029c71f8025008e3a9c9dc882110be01ec2208e0f0d7203dc0bd853c808f01ec12080611d3e17b4216804700f638fc03c88991d5a207c43881f50d7203da030c07b008e09bc03c8ead1c7e2264410887904ea020c7444047808e3a8c35e8060808f029c373809b1d5a38fc023889902aa208474488790107031404180f6814f090403d40479d42026c75684b503ee01ec1f08e9d008e3a9204dc0e500f5018671f86e71d46046c7548ea10c76018404d4095854610ca041c6b900f7020c17080a701ee02bc71f807b012a3a241608ab70409029e17080a71c7e02be8ce8ea4813701ec05d8e3f0146093407b86b91aa2128c1708ead077a0eec04a8e890582026a03cc07b02363aa41f680bb00f2033a03dc07b01073ab408d8ea907de3a8203dce3f1cf21b9c2238ea7015e0b8403d80af1cf238fc223805d0bde092c01285a70dce226449e87db025e03ec40e881f02b2448c04182350142120c10540af9c7e39e42f7824b0dce12fc8a8893d103a18e48918263046901ee3348ea304ea0b0c744817901ed01e631d8ea080c3169c1f68e7922ee21bc891823504a6293c4a2848d0fbd)) (q (ReplayFast.packedGroup 6 0x11665380c902d202f2011cd47049e364c6c48022807700cc10180030042324401080330406000c016825f0eba0f0401d821105ea4bd201dc039007a442c4a84033805a097c010803d1b1600240058033007601141e0804b229208740e4858f204a1882025c8d90041011601d8033004200fe01e88d903e202e41e1403b806600340058009007200d40168261004200f41dc83bd0202135c46c807f2292138c1c688cd0386329c07f808f1ec500e60348031012d00d601e8021006a1ae41c588d9229100d601e81b7004207ac016826101d60ee41df80b905e2446c1a481a280570ddc0108baf23dd009e39b91bc804b466c01891ef0b0e0dfc5f58025065e0d0c18a830f043a0d44031876704da00b2012d1ef01d62fac8cd8587006200f40f581632b5a093c3af802d10c60242011cca70199006e1938000803319c401c4001803200940138001268e005c117800f013201143bd80c901b200fc29f803b1522016c1f780dc803300040468001001e009401380170d22006400d8023008a52d40dc808321a5008e0008025004e005c11785d50002003c0128027002e4d1c34881f90f322a440dc89970b86034200dc037003200040078025004e005c348822f0ba600aca5a83cc803300040078025004e005c348822f03f21e6400c80c9173626f43c08a9103c2174c0598a430192558c0dc802321a64344052871b003500ae000800f149500961d68020803300649488000803300942918001268e0004013803505c6009c189822f00c2175401280890002003c18180190e322f52012c22f00560d5411780610ba6009400091df034a02240078303060e1a44a5a90d280570004007830300c20af43028089011a0a2c2e98e2f10fa22343948306804b01840448001001e0c0c01382bd0c0a0dcc01a852c8033009c0308001001e0c0c3be8089039e0b8a003c69f0622175481c40058ffa0082000c0210002001c5a087fd0009001e0008007175a2b1400c830500aa0224174861d014222dc94c8ba710f62da44df91b51ac2058c8ed875b106500161178001158a01540038bad0c0a0064182808905d2291415f863f10f607c408f880107861d7445d92f504be096414181df02ae00145b48bab280626fc0d78ba2800b0d9c9a64001958a01540038bad0c0a1df400c83050112231c1aa83bd004a08bc015817318fe2da41cf86ff148a175431f887d19b2223439180010cda19ac0dc86190c2e1f3c0028fe08057009456283bb00aa001c5d686050efa006404482e9137e021c0f081af264213fc5d18b411716516c05b8a4503be047c15f402586aa2b1402a8007175a0224174804b16d20e0404380250055012e0288ac500aa02240038bad25322d0419883990dfe0d541748055011200645628007175a00940158075060a012c09180570a46056c5c54051958a01540448007175a291437f83550c0a1df42749073018e027443f887d173a2d845ca884b111a353425687228057030430291a90f55001e1d68ac500320c1402a808905d22f6c3c689bf010e07840158355147a056404f800700d60404613873b00a2148c943409f80560eb451e8ac507760d5452282e900320c145ed89bf03c2021c02a8089045e0afc18880b10186030404f80511b82071411840b18baa1e040ac87ad0f521eac3d8889710021f0444292a102fa183431f813501e61d4c19a814f03da13a4362402b80320c146a040198032009402a8a450bae2b1401083b9034a062401e8eeb049a47bc727402581620ba200cc2e9004a2e5401580bf00320b8205fc05501e612fc27084f7148a091c2eb93f920f24e8c5c2402b80aa022411785d327f2419200cccd900aa0ba401580271a420064409884b07d213a427b813f22e2251410b83cf1e6d00ae0638b9d005607dc27580be80570ba409f802480330ba402a80890b9a33644df81e119ba2e2c65c861d168202dc30a80cf025a0fe409c802b01c20062067c2e9004b0094058c05314890226044809981324a4411740998f02120c04c800f060602c417680db019e174c6db827f060e0376277869d0d6e52d429384870995036e24180da8163120c05880db81b20a32058c09909ea120c04c800f06061adc18394b5223a470c145833f004e14d41b895d70a7e089413f409989060ba201ac08d06e100be73484bf1dd9005e27c91c2802b176401a400fa6a611643c5909d005e005c05882452576003c2a085c1013200547a640b1802e427406483a708fa03fc118409991523d342b88099079211dc2ca8e80813312a477f4017a13a17040f9878b0afa00f4017909d2522003c0dc80990362026400b87392b1a06cc0ba80f5016208c2065c5d50c9d01ce03983788173000c8a4408797ce0ba202eca910275015e02b822080970c9435481831bd5011e24182a0806b05a401b402fa256008200ac0b5002a01ac9a485450e66034411e8463284238b200ac7330e7200d455a85c1016a00d402387330e722ad4284802f0e5a1c5c00a804b0196034200ac015082e01cc9ed80e327e60b54558823101fa01747ab40478e661ce401a8ab50b821a0c34587330e7200d455a850909fa00bc396806b0e2e0b7c04380b9008e2ac205cc2310592000c151805d1f8e3d5c861904120ce12bc06e8a070622263202ec4450b4e026405a816b180e0ed402e886f2246) (q (ReplayFast.packedGroup 6 0x5c00240018006002423680090372008436b86e90ffa00f488c8077014e002c1bc80008013003401081f1007a075451880a30f261ff416380cd1aa2175c029802e800300b42ac8000800f00841968005801a00cc01080030116003400380050282470a002c00500060adc001800d000a001c00480a3005a2ca456d8ba102760052004c00500060c8402182b701460014289800d011a003c00180090059001e0028513001a02340078003000e0c8426c8c230152028c15b8009967a03f496081e10efa07f45894007800e003400884e9000a000c009800901460adc5948adb1b6e0056a318b12802700343cc92bb001a003c3488799000a07cc0dc8003163e03442e182e48023470c0064009801e36645748b3d16522b6c58f8ba1036a2cc2003c00500062c1c002800d011a01f40028513001a02340078003000e0adc07e80ab0a71001e00180a2800b000c051800d011a000c07e8005002207840298c050906008400a800d0372000c016800700020c5c0098a910011004e00083170f320dec0c480190772148c06580230aed0026241800f162a2cac2778831113a20340044007805a001400881e100a63014010800d001e000c1938a91000e04ec58a4007801a00845488d99000a00440f08053180a000c0098b0b0cde001a009ca9117f203c4016400795c22c2c58681cd291e2b32002c0110f02008400a800d001e06e4001802d059a094c0028d99064e0aac16884f10cde073445588a5112e001c4009369056a4d44721890e800b003c1668001062e0dec0c483b900090046001845b001a00840078003090600b451b80150372000c5158011064e017454880ae802319bc007869121a500360068011000602b400a81b9007a3b52008c0030022014c0ea4011800628c2006c00316690026adb83fa800b1a440654003805a008400286b70372005400483b9002200340c4800301d6102c88d80011e361c3a008c005001200f435b81b9077203ac02040098012004435c8d51007a001435b81b9003a3a94068801300020dfc1608f1104424c2482a40098022001400a86b70372007400488d100e200e48689065007a354435c80370c0e004c01a81fa8013096c00883bb077a001435b81b9007a354435c9241029623641fe811d0076007c1bf834100020024255803e803f001435b81b906fa402c005925a8023001435b81b923be06240088005002a1adc0dc801d11a201c48688249203d0046081800d801a0c1401e8011060a062400f80211a82477c0db8990803f0074015824d0022202200ac6b700290046018806701250036010803d04b6003423d83270282071c000933b02c10036010803d003e0034008401f807a47bc008ce730311003612e919b00ce00943558026800b008400286b9002202d400283b9003e1e4c00e803d2ae216bc16d8d09001a01143b485f9220e0534646833d0b1a12aca2c40458022001416d8001007a02d41dc81b301aa0a947524011800a0ee400e8011008a0dfc01e911900ee00b403d800b04861562022d1430021004e1588c5a802300f400f800507721e4c37986a503c63854016800906fe402c00880132736009e00e8589040206f2004c03d0002080c00483dd004e2512020cff11da609340f491fa800b001400fc01f004100fe8de8945054a04ca01dc2c106724dca00fc03d00760ee400f911b0006102c02780008077144c0dc801d007a051c01d802d007a04048ef8799003a01b496091370276234426a8072807700ec02380408077144c0dc801d007300f40a3403585820002015c01d1cee279a011c00f09f21a4200ec02b004207e43cc82c707da008c00e91df08160bac001805f0002066c01a81852062092c800403583363c7c1598ef4803b00ac010801702160fb4011801d1aa200d401d8038806b007401580231e9a008400b810b1aa212643cc802d03f200d416383ed007e041c1eb9151103e21c440e9123183e41341779002807f00ac01080170046007401dcf4d08a20212015c023003a1144015403981363da2015c02b2bf200ec00e80388077008c00e803b2bf200ae1f6802b0046007401dc03b156100ae00e802b007300e401dcec305a900e6011801d0462354403786b903ae00840168f4d077a0eec01a82a700020e2c1a6402b84b2050c92b834504ee02ec03c83bd00920e92011c02103e2466c2c3802d004247bc0188241003a008c040818f061d008e22680970b8201945d7401d80460084016826104be0074034844b048200c48cd8377005616240f5804d032d00d612f82c101ce0bda00ec035005a00846c5801d00721d741de8ab101a600ec13a92f4807700f4025401d805a094c010803d1b160ee420582eb2236000c558805f0002066c00e82b301ae093477a401d81ee00748184039804200f401c851b229100e60108c9100420e341dd95ad007a008c22b80350aae14442878058806b008401a8289040900d601080350512080a01ac58700421e640fc82c7007a002446c821c80672a4401040238046102c019802100464cec2d78d1705920024895868d276e4b7c10e403380420b3c01191d31aa200fa011c02d04c2008c062846c804700e4016825f04c2008401a80330406081c2c3858900760eec35c83bd071a0dfc0118051008a364c0ef824f05f20a52028c5fb1b1212240ef82f9049d) (ReplayFast.packedGroup 1 0x3000e000403f80208003001c002802103e2031c0568001012a00f463c8cfb1b8a008406680950f2638541d480288003008400d80010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34048 : (runProg 6 (evenMask 217) (s34048,get4 s34048 0) p34048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h48 h76 h82 h84 h86 h88 h104 h106 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7412,(R u1 Z4 1)⟩,⟨(R u82 Z910 82),(R Z5173 u106 106),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1885,Z5707,Z1885,Z1885⟩,⟨Z2763,Z6655,Z2763,Z2763⟩⟩,⟨⟨Z270,Z3829,Z7704,Z270⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5288 u48 48) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2046,(R Z5828 u48 48),Z2046,Z2046⟩,⟨Z2995,Z6788,Z2995,Z2995⟩⟩,⟨⟨(R Z485 u12 12),(R Z4783 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1392,(R (R Z5383 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2303,Z6011,Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6896,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R Z5058 u84 84),Z695,Z695⟩,⟨Z1529,(R Z5555 u48 48),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6340,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7079,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3637,(R (R Z7472 u104 104) u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z978,(R (R Z5195 u84 84) u86 86),Z978,Z978⟩,⟨Z1923,(R Z5737 u106 106),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6688,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7777 u104 104),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R (R Z5308 u48 48) u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2134 u106 106),(R Z5845 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6822 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4818,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z5402 u86 86) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,Z6067,Z2347,Z2347⟩,⟨Z3198,Z6962,Z3198,Z3198⟩⟩,⟨⟨Z717,(R Z5077 u86 86),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5575,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6484,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7616 u104 104) u118 118),(R u65 Z117 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5226 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u34 Z1941 34),Z5794,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2883 u24 24),Z6720,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4285 u86 86) u106 106),(R Z7820 u104 104),(R Z376 u24 24)⟩,⟨(R u82 Z1319 82),(R (R Z5333 u86 86) u106 106),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2159,Z5861,Z2159,Z2159⟩,⟨Z3085,Z6850,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z607 76),(R Z4869 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1482,(R Z5427 u48 48),Z1482,Z1482⟩,⟨Z2377,Z6127,Z2377,Z2377⟩,⟨(R Z3228 u118 118),(R Z7002 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z739 15),Z5113,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1652 88),(R Z5618 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7153 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,(R Z7668 u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5255 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2002,(R Z5811 u48 48),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R Z6741 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4754,Z7843,(R u65 Z437 65)⟩,⟨Z1337,(R Z5355 u86 86),Z1337,Z1337⟩,⟨Z2237,Z5907,Z2237,Z2237⟩,⟨Z3110,Z6875,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),(R Z4887 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R Z5517 u48 48),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7031,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5142,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5656 u106 106),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R Z2695 u84 84),Z6620,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3528,(R Z7170 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7427 u104 104),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5177 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1894 u33 33),Z5723,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2773,Z6663,Z2773,Z2773⟩⟩,⟨⟨Z282,Z3842,(R (R Z7716 u104 104) u118 118),Z282⟩,⟨Z1260,(R (R Z5295 u84 84) u106 106),Z1260,Z1260⟩,⟨Z2095,(R Z5833 u48 48),Z2095,Z2095⟩,⟨Z3006,Z6806,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z496 76),(R Z4790 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1396,(R Z5389 u86 86),Z1396,Z1396⟩,⟨Z2326,Z6020,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6917,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,(R Z5064 u84 84),Z703,Z703⟩,⟨Z1536,(R Z5559 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z6424 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7101,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7486 u118 118),(R u65 Z62 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5200 u84 84) u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1927,Z5741,Z1927,Z1927⟩,⟨(R u127 Z2840 127),(R Z6696 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7788,(R u79 Z331 79)⟩,⟨Z1294,(R Z5312 u84 84),Z1294,Z1294⟩,⟨(R u34 Z2141 34),(R (R Z5849 u48 48) u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3051 127),Z6826,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4822 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,(R Z5406 u86 86),Z1433,Z1433⟩,⟨Z2355,Z6080,Z2355,Z2355⟩,⟨Z3202,Z6973,Z3202,Z3202⟩⟩,⟨⟨Z721,(R Z5082 u86 86),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5581 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6508 u104 104),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3392,(R Z7126 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7623,(R u65 Z128 65)⟩,⟨Z1085,(R Z5233 u84 84),Z1085,Z1085⟩,⟨Z1948,(R (R Z5798 u48 48) u106 106),Z1948,Z1948⟩,⟨(R u88 Z2903 88),Z6725,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4416,(R (R Z7825 u104 104) u118 118),(R u88 Z382 88)⟩,⟨(R u82 Z1323 82),(R Z5338 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2210,(R Z5865 u48 48),Z2210,Z2210⟩,⟨Z3094,Z6855,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z611 76),Z4873,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1493,Z5462,Z1493,Z1493⟩,⟨Z2384,(R Z6143 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z7011,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5120 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5626,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7157 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3771,Z7674,(R u65 Z227 65)⟩,⟨Z1171,(R (R Z5264 u48 48) u84 84),Z1171,Z1171⟩,⟨Z2022,Z5816,Z2022,Z2022⟩,⟨Z2965,Z6745,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4764 u48 48),(R Z7849 u118 118),(R u65 Z447 65)⟩,⟨Z1366,(R Z5361 u86 86),Z1366,Z1366⟩,⟨Z2242,Z5939,Z2242,Z2242⟩,⟨Z3114,Z6880,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z657 79),Z4891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z5528 u48 48),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6250,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7035,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5157,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1825 36),(R Z5673 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6631 u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3540,(R Z7325 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7437 u104 104),(R u65 Z24 65)⟩,⟨Z960,Z5182,Z960,Z960⟩,⟨Z1901,(R Z5728 u48 48),Z1901,Z1901⟩,⟨Z2778,Z6671,Z2778,Z2778⟩⟩,⟨⟨Z291,Z3854,(R Z7725 u118 118),Z291⟩,⟨Z1267,(R (R Z5299 u48 48) u84 84),Z1267,Z1267⟩,⟨(R Z2108 u33 33),Z5837,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3014 u106 106),Z6812,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4795 u48 48) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1403,(R Z5394 u86 86),Z1403,Z1403⟩,⟨Z2330,Z6027,Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6929,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,(R (R Z5069 u48 48) u84 84),Z707,Z707⟩,⟨Z1545,(R Z5566 u106 106),Z1545,Z1545⟩,⟨(R u113 Z2531 113),(R Z6443 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z7105 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,(R Z7586 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1025,Z1025⟩,⟨Z1932,(R Z5748 u48 48),Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6708,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7795,(R u79 Z341 79)⟩,⟨Z1304,(R Z5319 u86 86),Z1304,Z1304⟩,⟨Z2146,(R Z5853 u48 48),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6832 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4829,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,(R Z5410 u86 86),Z1447,Z1447⟩,⟨Z2365,Z6092,Z2365,Z2365⟩,⟨Z3213,Z6979,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),(R Z5086 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1628 u24 24),Z5585,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6524,Z2594,Z2594⟩,⟨Z3397,(R Z7143 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7636 u104 104),Z141⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5240 u84 84) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5802,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6729 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4617,(R (R Z7830 u104 104) u118 118),(R u88 Z393 88)⟩,⟨Z1327,(R Z5344 u86 86),Z1327,Z1327⟩,⟨Z2218,(R Z5870 u48 48),Z2218,Z2218⟩,⟨Z3099,(R Z6863 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z615 76),Z4877,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1497,(R Z5489 u106 106),Z1497,Z1497⟩,⟨Z2394,Z6152,Z2394,Z2394⟩,⟨(R u63 Z3239 63),(R Z7017 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5129,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1770 36),(R Z5637 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2656,Z6599,Z2656,Z2656⟩,⟨Z3509,Z7162,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3813,Z7679,(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),(R Z5277 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2028 u104 104),(R Z5820 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,(R Z6772 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4769 u84 84),Z455,Z455⟩,⟨Z1376,(R (R Z5366 u86 86) u106 106),Z1376,Z1376⟩,⟨(R u36 Z2256 36),Z5966,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3118,Z6885,Z3118,Z3118⟩⟩,⟨⟨Z669,Z4895,Z669,Z669⟩,⟨Z1514,Z5534,Z1514,Z1514⟩,⟨Z2493,Z6282,Z2493,Z2493⟩,⟨(R u127 Z3259 127),Z7062,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5162,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R (R Z5689 u48 48) u106 106),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u49 Z2712 49),(R Z6639 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R Z7341 u118 118),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3619,(R Z7454 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5189 u48 48),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1918,(R Z5733 u106 106),Z1918,Z1918⟩,⟨(R u63 Z2811 63),Z6680,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3861,Z7731,(R Z297 u86 86)⟩,⟨(R Z1282 u81 81),(R (R Z5303 u48 48) u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2125,(R Z5841 u106 106),Z2125,Z2125⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4804,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z5398 u86 86) u106 106),Z1412,Z1412⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨Z3194,Z6941,Z3194,Z3194⟩⟩,⟨⟨Z712,(R Z5073 u86 86),Z712,Z712⟩,⟨(R Z1551 u86 86),(R Z5570 u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6468 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z7113,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R Z7603 u118 118),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z5215 u84 84) u106 106),Z1063,Z1063⟩,⟨(R u34 Z1936 34),(R Z5789 u106 106),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3883,(R Z7810 u118 118),Z349⟩,⟨Z1315,(R Z5325 u86 86),Z1315,Z1315⟩,⟨(R u34 Z2153 34),(R Z5857 u48 48),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3073,Z6836,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z602 76),(R Z4852 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1478,(R Z5415 u86 86),Z1478,Z1478⟩,⟨(R Z2369 u48 48),Z6106,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3222,Z6988,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z732 15),Z5104,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1643 88),(R Z5601 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2621 113),Z6572,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7148,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3739,Z7657,(R u76 Z178 76)⟩,⟨(R u88 Z1156 88),(R Z5246 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6736,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4680 u48 48),Z7836,(R u1 Z414 1)⟩,⟨(R u82 Z1331 82),(R Z5349 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2229,Z5882,Z2229,Z2229⟩,⟨Z3106,(R Z6868 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),(R Z4883 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,(R Z5493 u106 106),Z1502,Z1502⟩,⟨Z2398,Z6160,Z2398,Z2398⟩,⟨(R u63 Z3247 63),(R Z7021 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5136,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z5642,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),Z6608,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3515,Z7166,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z261,Z3823,Z7686,Z261⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5282 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u36 Z2037 36),(R Z5824 u48 48),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2987,Z6781,Z2987,Z2987⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4777 u84 84) u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1387,(R Z5370 u86 86),Z1387,Z1387⟩,⟨(R u76 Z2287 76),(R Z6003 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3122,Z6892,Z3122,Z3122⟩⟩,⟨⟨Z690,(R Z4899 u48 48),Z690,Z690⟩,⟨Z1518,(R Z5538 u48 48),Z1518,Z1518⟩,⟨(R Z2502 u104 104),(R Z6288 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,Z7071,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z794 79),Z5166,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1835 36),(R Z5694 u48 48),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2743 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R (R Z7381 u104 104) u118 118),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7420,(R u1 Z5 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z5174 u48 48) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1886,(R Z5718 u106 106),Z1886,Z1886⟩,⟨Z2767,Z6656,Z2767,Z2767⟩⟩,⟨⟨Z272,Z3830,(R Z7713 u104 104),Z272⟩,⟨Z1235,(R Z5291 u84 84),Z1235,Z1235⟩,⟨(R u36 Z2049 36),Z5830,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2998,Z6790,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z486 76),(R Z4785 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R (R Z5386 u48 48) u86 86),Z1393,Z1393⟩,⟨Z2316,Z6015,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z6898,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,(R Z5060 u84 84),Z696,Z696⟩,⟨Z1530,Z5556,Z1530,Z1530⟩,⟨(R u49 Z2518 49),Z6407,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7098,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7473 u104 104),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5196 u84 84) u86 86),Z979,Z979⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z6691,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R Z7779 u104 104),(R u15 Z309 15)⟩,⟨Z1288,(R (R Z5309 u48 48) u84 84),Z1288,Z1288⟩,⟨Z2135,(R Z5846 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6823,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4819 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,(R Z5403 u86 86),Z1427,Z1427⟩,⟨Z2348,Z6068,Z2348,Z2348⟩,⟨Z3199,Z6968,Z3199,Z3199⟩⟩,⟨⟨Z718,(R Z5079 u86 86),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5577 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6488 u118 118),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3375,(R Z7121 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R Z7617 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5228 u84 84) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u34 Z1942 34),Z5795,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2884 u24 24),Z6722,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4309 u86 86),(R (R Z7821 u104 104) u118 118),(R Z377 u24 24)⟩,⟨Z1320,(R Z5334 u86 86),Z1320,Z1320⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨Z3086,Z6851,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z608 76),Z4870,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1483,Z5429,Z1483,Z1483⟩,⟨Z2378,Z6135,Z2378,Z2378⟩,⟨(R Z3229 u118 118),Z7006,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z5114,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,Z5619,Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z6583,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z7154 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3763,(R Z7669 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R Z5257 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2015,(R Z5812 u48 48),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6742,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4757,Z7845,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5356 u86 86) u106 106),Z1341,Z1341⟩,⟨Z2238,Z5911,Z2238,Z2238⟩,⟨Z3111,(R Z6876 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z647 79),(R Z4888 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5519,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6234,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7032 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5144 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R u34 Z1820 34) 36),(R Z5659 u48 48),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6623 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3534,Z7171,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7429,(R u65 Z20 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5178,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1896 u33 33),Z5724,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2774,Z6664,Z2774,Z2774⟩⟩,⟨⟨Z284,Z3845,(R Z7717 u104 104),Z284⟩,⟨Z1262,(R (R Z5296 u84 84) u106 106),Z1262,Z1262⟩,⟨(R Z2104 u33 33),(R Z5834 u48 48),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3009,Z6807,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z497 76),(R Z4791 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1398,(R (R Z5390 u86 86) u106 106),Z1398,Z1398⟩,⟨Z2327,(R Z6023 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6920,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R Z5065 u84 84),Z704,Z704⟩,⟨Z1538,(R Z5562 u48 48),Z1538,Z1538⟩,⟨(R u113 Z2527 113),Z6428,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7102,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7487,(R u65 Z63 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u34 Z1929 34),Z5742,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2841 127),(R Z6703 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z7789 u118 118),(R u79 Z334 79)⟩,⟨Z1295,(R Z5313 u86 86),Z1295,Z1295⟩,⟨Z2142,(R Z5850 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6827 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4823,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1436 76),(R Z5407 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2356,Z6084,Z2356,Z2356⟩,⟨Z3203,(R Z6975 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z722,(R Z5083 u86 86),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5582 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z6511,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,Z7127,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R Z7625 u118 118),(R u65 Z129 65)⟩,⟨Z1086,(R Z5234 u84 84),Z1086,Z1086⟩,⟨Z1959,(R Z5799 u106 106),Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z6726,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u88 Z385 88),Z4532,(R Z7826 u104 104),(R u88 Z385 88)⟩,⟨Z1324,(R Z5339 u86 86),Z1324,Z1324⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨Z3095,(R Z6856 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z612 76),Z4874,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1494,(R Z5474 u106 106),Z1494,Z1494⟩,⟨Z2388,(R Z6144 u104 104),Z2388,Z2388⟩,⟨(R u63 Z3235 63),Z7012,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5121,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R (R Z5634 u48 48) u106 106),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,⟨Z3462,Z7158,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3773,Z7675,(R u65 Z232 65)⟩,⟨Z1174,(R Z5265 u84 84),Z1174,Z1174⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,(R Z6746 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z4766,Z7850,(R u65 Z449 65)⟩,⟨Z1369,(R Z5362 u86 86),Z1369,Z1369⟩,⟨(R u36 Z2244 36),Z5943,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3115,(R Z6881 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),Z4892,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1511,Z5530,Z1511,Z1511⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7036 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5158 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1828 36),(R Z5676 u48 48),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2700,(R Z6632 u104 104),Z2700,Z2700⟩,⟨Z3542,Z7329,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7439,(R u65 Z25 65)⟩,⟨Z961,(R Z5183 u48 48),Z961,Z961⟩,⟨Z1905,Z5730,Z1905,Z1905⟩,⟨Z2779,Z6672,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u86 86),Z3858,Z7726,(R Z294 u86 86)⟩,⟨Z1268,(R Z5300 u84 84),Z1268,Z1268⟩,⟨(R Z2109 u33 33),(R Z5838 u106 106),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3015 u106 106),Z6814,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z512,(R Z4796 u86 86),Z512,Z512⟩,⟨Z1405,(R Z5395 u86 86),Z1405,Z1405⟩,⟨Z2338,Z6031,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6930 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,(R Z5070 u84 84),Z708,Z708⟩,⟨(R Z1547 u86 86),(R Z5567 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2532 113),(R Z6444 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),Z7106,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3677,(R Z7598 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1031,(R (R Z5205 u84 84) u86 86),Z1031,Z1031⟩,⟨Z1933,(R Z5749 u48 48),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6711 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7796 u118 118),(R u79 Z343 79)⟩,⟨Z1307,(R (R Z5320 u86 86) u106 106),Z1307,Z1307⟩,⟨(R u34 Z2147 34),Z5854,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3063 127),Z6833,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4831 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1452,(R (R Z5412 u48 48) u86 86),Z1452,Z1452⟩,⟨Z2366,(R Z6095 u118 118),Z2366,Z2366⟩,⟨Z3215,(R Z6980 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),(R Z5087 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,Z5586,Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z6527 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z7144,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3735,Z7640,(R u36 Z160 36)⟩,⟨Z1129,(R (R Z5243 u48 48) u84 84),Z1129,Z1129⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5803 u48 48),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6730,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4636 u48 48),(R Z7831 u104 104),(R u88 Z396 88)⟩,⟨(R u82 Z1328 82),(R (R Z5345 u86 86) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨Z3100,(R Z6864 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z616 76),(R Z4879 u48 48),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1499,(R (R Z5490 u48 48) u106 106),Z1499,Z1499⟩,⟨(R Z2395 u106 106),Z6155,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7018 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5131 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5638,Z1808,Z1808⟩,⟨(R u36 Z2664 36),Z6600,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3510,Z7163,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3814,(R Z7680 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),(R (R Z5278 u84 84) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2029,(R Z5821 u106 106),Z2029,Z2029⟩,⟨Z2981,Z6774,Z2981,Z2981⟩⟩,⟨⟨Z459,(R Z4770 u84 84),Z459,Z459⟩,⟨Z1377,(R Z5367 u86 86),Z1377,Z1377⟩,⟨Z2274,Z5987,Z2274,Z2274⟩,⟨Z3119,Z6886,Z3119,Z3119⟩⟩,⟨⟨Z671,Z4896,Z671,Z671⟩,⟨Z1515,(R Z5535 u106 106),Z1515,Z1515⟩,⟨Z2496,Z6283,Z2496,Z2496⟩,⟨(R u127 Z3260 127),Z7065,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5163,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 (R u34 Z1832 34) 36),(R Z5690 u106 106),(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨(R u49 Z2719 49),(R Z6640 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z7351 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z7458,Z35⟩,⟨(R (R Z966 u81 81) u84 84),Z5192,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1919,(R (R Z5734 u48 48) u106 106),Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R Z6683 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u86 86),Z3862,(R Z7732 u118 118),(R Z298 u86 86)⟩,⟨(R Z1283 u81 81),(R Z5304 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2130 u106 106),(R Z5842 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3023 63),Z6818,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4806 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1421,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1421,Z1421⟩,⟨Z2343,Z6052,Z2343,Z2343⟩,⟨Z3195,Z6943,Z3195,Z3195⟩⟩,⟨⟨Z714,(R Z5074 u86 86),Z714,Z714⟩,⟨(R Z1552 u86 86),(R Z5571 u106 106),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6475,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7612 u104 104),(R u1 Z104 1)⟩,⟨Z1064,(R Z5221 u84 84),Z1064,Z1064⟩,⟨(R u34 Z1937 34),Z5790,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2871,Z6716,Z2871,Z2871⟩⟩,⟨⟨Z353,Z3885,(R Z7813 u118 118),Z353⟩,⟨(R u82 Z1316 82),(R Z5327 u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z2154 34),(R Z5858 u48 48),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3075,(R Z6837 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u76 Z604 76),(R Z4855 u48 48),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1479,(R Z5416 u86 86),Z1479,Z1479⟩,⟨(R Z2370 u48 48),Z6108,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3224 u118 118),Z6989,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),Z5106,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u88 Z1646 88),(R Z5604 u48 48),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2622 113),(R Z6575 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7149,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3741,(R Z7658 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),(R Z5247 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1978,(R Z5807 u48 48),Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z6737,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4696 u48 48),Z7837,(R u1 Z415 1)⟩,⟨(R u82 Z1332 82),(R Z5350 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2230,Z5883,Z2230,Z2230⟩,⟨Z3107,Z6870,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z622 15),(R Z4884 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z5495 u48 48),Z1503,Z1503⟩,⟨(R Z2399 u106 106),(R Z6163 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),Z7026,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5137,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z5643 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6612,Z2678,Z2678⟩,⟨Z3517,Z7167,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z262,Z3826,(R Z7687 u118 118),Z262⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5283 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,Z5825,Z2040,Z2040⟩,⟨Z2989,Z6782,Z2989,Z2989⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4780 u48 48) u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1388,(R Z5371 u86 86),Z1388,Z1388⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6004 u104 104),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3123,Z6893,Z3123,Z3123⟩⟩,⟨⟨Z691,(R Z4900 u48 48),Z691,Z691⟩,⟨Z1519,Z5540,Z1519,Z1519⟩,⟨Z2503,Z6290,Z2503,Z2503⟩,⟨(R u63 Z3265 63),Z7074,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5168 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1843 36),Z5697,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2744 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7387,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7421 u118 118),(R u1 Z12 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5175 u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1892 u33 33),Z5719,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2768,Z6659,Z2768,Z2768⟩⟩,⟨⟨Z275,Z3831,(R Z7714 u104 104),Z275⟩,⟨Z1236,(R (R Z5293 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨Z3002,(R Z6791 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z488 76),(R Z4786 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1394,(R Z5387 u86 86),Z1394,Z1394⟩,⟨Z2318,Z6016,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6899 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,(R Z5061 u84 84),Z697,Z697⟩,⟨Z1532,Z5557,Z1532,Z1532⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6416,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3273 63),Z7099,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3641,Z7480,(R u34 (R u1 Z42 1) 34)⟩,⟨Z980,(R (R Z5197 u84 84) u86 86),Z980,Z980⟩,⟨(R u34 Z1925 34),(R Z5739 u48 48),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u127 Z2834 127),Z6692,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z7780 u104 104) u118 118),(R u15 Z320 15)⟩,⟨Z1291,(R Z5310 u84 84),Z1291,Z1291⟩,⟨(R u34 Z2138 34),(R (R Z5847 u48 48) u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z3049 127),Z6824,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4820,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1430 76),(R (R Z5404 u48 48) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2353,(R Z6075 u104 104),Z2353,Z2353⟩,⟨Z3200,(R Z6969 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z719,(R Z5080 u86 86),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5578,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6504,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,Z7619,(R u65 Z126 65)⟩,⟨(R Z1075 u81 81),(R (R Z5231 u48 48) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u34 Z1943 34),(R Z5796 u106 106),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2885 u24 24),Z6723,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4341 u106 106),(R Z7822 u104 104),(R Z378 u24 24)⟩,⟨Z1321,(R (R Z5336 u48 48) u86 86),Z1321,Z1321⟩,⟨Z2191,(R Z5863 u48 48),Z2191,Z2191⟩,⟨Z3092,Z6853,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z609 76),Z4871,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1490,(R Z5447 u106 106),Z1490,Z1490⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨(R u63 Z3232 63),Z7008,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5621 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6584,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7155 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3765,(R Z7670 u104 104),(R u65 Z225 65)⟩,⟨Z1167,(R Z5259 u84 84),Z1167,Z1167⟩,⟨Z2016,(R Z5813 u48 48),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6743,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4759,(R Z7846 u118 118),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5359 u48 48) u86 86),Z1343,Z1343⟩,⟨Z2240,Z5931,Z2240,Z2240⟩,⟨Z3112,Z6877,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),Z4889,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5521,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7033,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5146,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5661,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6624 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7431,(R u65 Z21 65)⟩,⟨Z917,(R Z5179 u48 48),Z917,Z917⟩,⟨Z1899,(R Z5725 u106 106),Z1899,Z1899⟩,⟨Z2776,(R Z6667 u118 118),Z2776,Z2776⟩⟩,⟨⟨Z286,Z3847,Z7722,Z286⟩,⟨Z1264,(R (R Z5297 u84 84) u106 106),Z1264,Z1264⟩,⟨(R Z2105 u33 33),Z5835,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3012 u106 106),Z6809,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4792 u86 86) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1399,(R Z5391 u86 86),Z1399,Z1399⟩,⟨Z2328,(R Z6024 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z6921,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,(R (R Z5066 u84 84) u106 106),Z705,Z705⟩,⟨Z1539,Z5563,Z1539,Z1539⟩,⟨(R u113 Z2528 113),Z6439,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z7103,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3660,(R Z7488 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5202 u84 84) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u34 Z1930 34),(R Z5743 u48 48),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2846 127),(R Z6704 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3877,Z7793,(R u79 Z335 79)⟩,⟨Z1298,(R Z5316 u86 86),Z1298,Z1298⟩,⟨(R u34 Z2144 34),(R Z5851 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3057 127),Z6828,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4824,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1439 76),(R (R Z5408 u48 48) u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2357,Z6087,Z2357,Z2357⟩,⟨Z3209,Z6977,Z3209,Z3209⟩⟩,⟨⟨Z723,(R (R Z5084 u48 48) u86 86),Z723,Z723⟩,⟨Z1606,(R Z5583 u48 48),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6512,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3394,(R Z7138 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R Z7630 u118 118),(R u65 Z130 65)⟩,⟨Z1096,(R Z5236 u84 84),Z1096,Z1096⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5800 u106 106),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨Z390,(R Z4596 u106 106),(R (R Z7828 u104 104) u118 118),Z390⟩,⟨(R u82 Z1325 82),(R Z5341 u86 86),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2214,Z5867,Z2214,Z2214⟩,⟨Z3096,(R Z6861 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z613 76),Z4875,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1495,(R Z5481 u106 106),Z1495,Z1495⟩,⟨Z2389,Z6147,Z2389,Z2389⟩,⟨(R u63 Z3237 63),(R Z7014 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5125,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5635 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2647,(R Z6595 u118 118),Z2647,Z2647⟩,⟨Z3464,Z7159,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3774,(R Z7676 u118 118),(R u65 Z233 65)⟩,⟨Z1181,(R Z5266 u84 84),Z1181,Z1181⟩,⟨(R Z2025 u104 104),(R Z5818 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2976,Z6747,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z4767,(R Z7851 u118 118),(R u65 Z450 65)⟩,⟨Z1371,(R Z5364 u86 86),Z1371,Z1371⟩,⟨Z2245,(R Z5947 u118 118),Z2245,Z2245⟩,⟨Z3116,Z6882,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z659 79),Z4893,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1512,Z5531,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7053,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5159,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 (R u34 Z1829 34) 36),Z5679,(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R u49 Z2706 49),(R Z6635 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z7336 u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7441,(R u65 Z28 65)⟩,⟨Z962,(R Z5187 u48 48),Z962,Z962⟩,⟨Z1911,Z5731,Z1911,Z1911⟩,⟨Z2806,Z6675,Z2806,Z2806⟩⟩,⟨⟨Z295,Z3859,Z7729,Z295⟩,⟨Z1273,(R Z5301 u84 84),Z1273,Z1273⟩,⟨Z2121,(R (R Z5839 u48 48) u106 106),Z2121,Z2121⟩,⟨(R Z3016 u106 106),Z6815,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4797 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1407,(R Z5396 u86 86),Z1407,Z1407⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨Z3175,Z6934,Z3175,Z3175⟩⟩,⟨⟨Z710,(R Z5071 u84 84),Z710,Z710⟩,⟨(R Z1548 u86 86),(R (R Z5568 u48 48) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2534 113),Z6452,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R Z7111 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7601,Z88⟩,⟨Z1046,(R (R Z5206 u84 84) u86 86),Z1046,Z1046⟩,⟨Z1934,Z5750,Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R Z6712 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7798 u104 104),(R u79 Z344 79)⟩,⟨(R Z1310 u18 18),(R Z5321 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u34 Z2150 34),Z5855,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3068,Z6834,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z600 76),Z4840,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1470,(R (R Z5413 u48 48) u86 86),Z1470,Z1470⟩,⟨Z2367,(R Z6096 u118 118),Z2367,Z2367⟩,⟨Z3216,(R Z6985 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),Z5093,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1630 u24 24),Z5597,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6528 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z7145 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3737,(R Z7641 u118 118),(R Z162 u12 12)⟩,⟨(R Z1153 u24 24),(R Z5244 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5804,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2940 113),Z6733,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4660 u48 48) u106 106),(R (R Z7832 u104 104) u118 118),(R Z401 u104 104)⟩,⟨(R u82 Z1329 82),(R Z5346 u86 86),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2223,Z5875,Z2223,Z2223⟩,⟨Z3101,(R Z6866 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z617 76),Z4880,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1500,(R Z5491 u106 106),Z1500,Z1500⟩,⟨(R Z2396 u106 106),Z6156,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3242 63),(R Z7019 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5132,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z5639 u48 48),Z1809,Z1809⟩,⟨Z2665,(R Z6603 u104 104),Z2665,Z2665⟩,⟨Z3512,Z7164,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3816,Z7684,Z247⟩,⟨(R u88 Z1228 88),(R Z5279 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u36 Z2031 36),(R Z5822 u106 106),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2984,Z6776,Z2984,Z2984⟩⟩,⟨⟨Z478,(R Z4772 u84 84),Z478,Z478⟩,⟨Z1381,(R Z5368 u86 86),Z1381,Z1381⟩,⟨(R u76 Z2275 76),Z5995,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3120,Z6888,Z3120,Z3120⟩⟩,⟨⟨Z688,Z4897,Z688,Z688⟩,⟨Z1516,Z5536,Z1516,Z1516⟩,⟨Z2499,Z6284,Z2499,Z2499⟩,⟨(R u127 Z3261 127),Z7067,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z5164,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 (R u34 Z1833 34) 36),(R Z5692 u106 106),(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨(R u113 Z2738 113),(R Z6643 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R Z7375 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7468 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5193 u84 84) u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1920,(R Z5735 u106 106),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R Z6684 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3863,(R Z7769 u104 104),(R Z299 u86 86)⟩,⟨(R Z1285 u81 81),(R Z5305 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2131 u106 106),(R (R Z5843 u48 48) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z6820,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4815,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1423 76),(R (R Z5400 u86 86) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3196,Z6945,Z3196,Z3196⟩⟩,⟨⟨Z715,(R Z5075 u86 86),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6479,Z2541,Z2541⟩,⟨Z3324,(R Z7116 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R Z7613 u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5222 u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1938,(R Z5792 u48 48),Z1938,Z1938⟩,⟨(R Z2881 u24 24),Z6718,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z366,Z3886,(R Z7817 u118 118),Z366⟩,⟨Z1317,(R Z5328 u86 86),Z1317,Z1317⟩,⟨Z2155,(R Z5859 u48 48),Z2155,Z2155⟩,⟨Z3082,Z6838,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z605 76),Z4858,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1480,(R Z5417 u86 86),Z1480,Z1480⟩,⟨(R Z2374 u48 48),Z6110,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R Z3225 u118 118),(R Z6990 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5108 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1647 88),Z5606,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2623 113),(R Z6576 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R Z7150 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,Z7659,(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z5249 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1980,Z5808,Z1980,Z1980⟩,⟨(R u113 Z2952 113),Z6739,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4751 u84 84),Z7839,(R u1 Z426 1)⟩,⟨Z1333,(R Z5352 u86 86),Z1333,Z1333⟩,⟨Z2235,Z5895,Z2235,Z2235⟩,⟨Z3108,(R Z6872 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4885 u48 48) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z5499 u48 48),Z1504,Z1504⟩,⟨(R Z2400 u106 106),(R Z6164 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3249 127),Z7028,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5139,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z5648 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6616,Z2684,Z2684⟩,⟨Z3521,(R Z7168 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z263,Z3827,(R Z7698 u104 104),Z263⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5284 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u36 Z2042 36),Z5826,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2990,Z6784,Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),(R Z4781 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1389,(R Z5372 u86 86),Z1389,Z1389⟩,⟨Z2295,Z6007,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6894 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨Z1520,Z5541,Z1520,Z1520⟩,⟨(R Z2504 u104 104),(R Z6323 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),(R Z7075 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5170,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5698 u48 48),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6651 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z7389,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3594,Z7423,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5176 u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1893 u33 33),(R Z5721 u48 48),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2769,Z6660,Z2769,Z2769⟩⟩,⟨⟨Z277,Z3832,(R Z7715 u104 104),Z277⟩,⟨Z1259,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2084,(R Z5832 u48 48),Z2084,Z2084⟩,⟨Z3004,Z6792,Z3004,Z3004⟩⟩,⟨⟨Z491,(R Z4787 u86 86),Z491,Z491⟩,⟨Z1395,(R Z5388 u86 86),Z1395,Z1395⟩,⟨Z2319,Z6019,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,(R Z5062 u84 84),Z702,Z702⟩,⟨Z1533,Z5558,Z1533,Z1533⟩,⟨(R u113 Z2525 113),(R Z6423 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7100 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3654,(R Z7481 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z990,(R (R Z5199 u84 84) u86 86),Z990,Z990⟩,⟨Z1926,Z5740,Z1926,Z1926⟩,⟨(R u127 Z2837 127),(R Z6695 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7781 u104 104),(R u79 Z328 79)⟩,⟨Z1292,(R Z5311 u84 84),Z1292,Z1292⟩,⟨Z2139,(R (R Z5848 u48 48) u106 106),Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z6825,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4821,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1432 76),(R Z5405 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2354,Z6079,Z2354,Z2354⟩,⟨Z3201,Z6971,Z3201,Z3201⟩⟩,⟨⟨Z720,(R (R Z5081 u86 86) u106 106),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5579,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6507 u104 104),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3380,Z7125,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,Z7622,(R u65 Z127 65)⟩,⟨Z1084,(R Z5232 u84 84),Z1084,Z1084⟩,⟨Z1944,(R Z5797 u106 106),Z1944,Z1944⟩,⟨(R u88 Z2892 88),(R Z6724 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4405 u48 48),(R Z7824 u104 104),(R Z379 u24 24)⟩,⟨(R u82 Z1322 82),(R Z5337 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2205,(R Z5864 u48 48),Z2205,Z2205⟩,⟨Z3093,(R Z6854 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z610 76),(R Z4872 u48 48),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1492,(R Z5457 u106 106),Z1492,Z1492⟩,⟨Z2383,Z6140,Z2383,Z2383⟩,⟨(R u63 Z3233 63),(R Z7009 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5118,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R Z7156 u104 104) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,(R (R Z7671 u104 104) u118 118),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z5261 u84 84) u106 106),Z1168,Z1168⟩,⟨Z2019,Z5814,Z2019,Z2019⟩,⟨Z2961,Z6744,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u106 106),Z7847,(R u65 Z446 65)⟩,⟨Z1364,(R Z5360 u86 86),Z1364,Z1364⟩,⟨Z2241,Z5935,Z2241,Z2241⟩,⟨Z3113,(R Z6879 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z656 79),(R Z4890 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,Z5523,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6246,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7034 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5147,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5662,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6628,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3539,Z7304,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7432 u118 118),(R u65 Z23 65)⟩,⟨Z922,Z5180,Z922,Z922⟩,⟨Z1900,Z5726,Z1900,Z1900⟩,⟨Z2777,(R Z6668 u118 118),Z2777,Z2777⟩⟩,⟨⟨Z288,Z3848,Z7724,Z288⟩,⟨Z1265,(R Z5298 u84 84),Z1265,Z1265⟩,⟨(R Z2107 u33 33),Z5836,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z3013,(R Z6811 u104 104),Z3013,Z3013⟩⟩,⟨⟨Z502,(R Z4793 u86 86),Z502,Z502⟩,⟨Z1401,(R (R Z5393 u48 48) u86 86),Z1401,Z1401⟩,⟨Z2329,Z6026,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z6925 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,(R Z5067 u84 84),Z706,Z706⟩,⟨Z1542,Z5564,Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6440,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7104,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7571 u104 104),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5203 u84 84) u86 86),Z1023,Z1023⟩,⟨(R u34 Z1931 34),(R Z5747 u48 48),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2847 127),Z6707,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R Z7794 u118 118),(R u79 Z340 79)⟩,⟨Z1301,(R Z5318 u86 86),Z1301,Z1301⟩,⟨(R u34 Z2145 34),(R Z5852 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3061 127),Z6830,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4825,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1442 u84 84),(R Z5409 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨Z3210,Z6978,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),(R Z5085 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1627 u24 24),Z5584,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6519,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7631,Z139⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5238 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5801 u106 106),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4608 u48 48),(R Z7829 u104 104),(R u88 Z391 88)⟩,⟨Z1326,(R Z5343 u86 86),Z1326,Z1326⟩,⟨Z2217,(R Z5869 u48 48),Z2217,Z2217⟩,⟨Z3097,Z6862,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z614 76),(R Z4876 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1496,(R Z5488 u106 106),Z1496,Z1496⟩,⟨Z2390,Z6148,Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R Z7016 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5127,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨(R u36 Z2655 36),(R Z6596 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3467,Z7160,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3810,Z7677,(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),(R Z5267 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2027 u104 104),(R (R Z5819 u48 48) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,Z6764,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4768 u84 84) u86 86),(R Z7852 u118 118),(R u65 Z452 65)⟩,⟨Z1375,(R Z5365 u86 86),Z1375,Z1375⟩,⟨(R u36 Z2250 36),Z5960,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3117,(R Z6883 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z660 79),(R Z4894 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,Z5533,Z1513,Z1513⟩,⟨Z2492,Z6279,Z2492,Z2492⟩,⟨(R u127 Z3258 127),Z7055,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5161 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5688 u106 106),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u49 Z2707 49),(R Z6636 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7338,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7443,(R u65 Z30 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5188 u48 48),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1912,(R Z5732 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z6679,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3860,(R Z7730 u118 118),(R Z296 u86 86)⟩,⟨Z1274,(R Z5302 u84 84),Z1274,Z1274⟩,⟨Z2122,(R Z5840 u106 106),Z2122,Z2122⟩,⟨(R Z3017 u106 106),(R Z6816 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4798 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1409,(R (R Z5397 u86 86) u106 106),Z1409,Z1409⟩,⟨Z2341,Z6038,Z2341,Z2341⟩,⟨Z3177,(R Z6939 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z711,(R Z5072 u84 84),Z711,Z711⟩,⟨(R Z1550 u86 86),(R Z5569 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),Z6464,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z7112,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7602,(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5207 u84 84) u86 86),Z1048,Z1048⟩,⟨(R u34 Z1935 34),Z5752,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R (R Z7801 u104 104) u118 118),(R u79 Z346 79)⟩,⟨Z1311,(R (R Z5323 u48 48) u86 86),Z1311,Z1311⟩,⟨(R u34 Z2151 34),Z5856,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z601 76),(R Z4842 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1471,(R (R Z5414 u48 48) u86 86),Z1471,Z1471⟩,⟨Z2368,Z6100,Z2368,Z2368⟩,⟨Z3219,Z6987,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),(R Z5095 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1631 u24 24),Z5599,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6532,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3738,(R Z7653 u104 104),(R u76 Z172 76)⟩,⟨(R Z1154 u24 24),(R Z5245 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5805,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z6735,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R Z4661 u106 106),Z7833,Z406⟩,⟨Z1330,(R (R Z5348 u48 48) u86 86),Z1330,Z1330⟩,⟨Z2224,Z5879,Z2224,Z2224⟩,⟨Z3105,(R (R Z6867 u104 104) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4881,Z618,Z618⟩,⟨Z1501,(R Z5492 u106 106),Z1501,Z1501⟩,⟨(R Z2397 u106 106),Z6159,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5134 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z5640,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6604 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3514,(R Z7165 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z258,Z3817,(R Z7685 u118 118),Z258⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5281 u48 48) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u36 Z2036 36),Z5823,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2986,(R Z6777 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R Z480 u12 12),(R Z4775 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1382,(R (R Z5369 u48 48) u86 86),Z1382,Z1382⟩,⟨(R u76 Z2278 76),Z5996,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3121,Z6890,Z3121,Z3121⟩⟩,⟨⟨Z689,(R Z4898 u48 48),Z689,Z689⟩,⟨Z1517,Z5537,Z1517,Z1517⟩,⟨(R Z2501 u104 104),(R Z6286 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),Z7069,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5165 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5693,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u113 Z2739 113),(R Z6644 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,(R Z7380 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7471 u104 104),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),(R (R Z5194 u84 84) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1922,(R Z5736 u106 106),Z1922,Z1922⟩,⟨(R u63 Z2821 63),Z6687,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z300,Z3864,(R Z7776 u104 104),Z300⟩,⟨(R Z1286 u81 81),(R (R Z5307 u48 48) u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2133 u106 106),(R Z5844 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z6821,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4817,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1424,(R (R Z5401 u86 86) u106 106),Z1424,Z1424⟩,⟨Z2345,Z6059,Z2345,Z2345⟩,⟨Z3197,Z6960,Z3197,Z3197⟩⟩,⟨⟨Z716,(R Z5076 u86 86),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5574,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6483,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7117,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R Z7615 u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5224 u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1940,Z5793,Z1940,Z1940⟩,⟨(R Z2882 u24 24),Z6719,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4024 u106 106),(R Z7819 u104 104),(R Z374 u24 24)⟩,⟨Z1318,(R Z5329 u86 86),Z1318,Z1318⟩,⟨(R u34 Z2156 34),Z5860,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3084,(R Z6849 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z606 76),Z4868,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1481,(R Z5424 u106 106),Z1481,Z1481⟩,⟨Z2376,Z6120,Z2376,Z2376⟩,⟨(R Z3227 u118 118),Z6991,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5111 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1650 88),Z5607,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2624 113),Z6579,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R Z7152 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R Z7665 u118 118),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R (R Z5251 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2001,Z5809,Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6740,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u86 86),Z7841,(R u65 Z434 65)⟩,⟨(R u82 Z1334 82),(R Z5354 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2236,Z5903,Z2236,Z2236⟩,⟨Z3109,Z6873,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),(R Z4886 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,Z5510,Z1505,Z1505⟩,⟨Z2401,Z6167,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7029 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5141 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5654,Z1817,Z1817⟩,⟨(R Z2694 u100 100),Z6619,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,Z7169,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z267,Z3828,Z7702,Z267⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5285 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u36 Z2043 36),Z5827,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2992,(R Z6786 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z484,(R Z4782 u84 84),Z484,Z484⟩,⟨Z1390,(R Z5382 u86 86),Z1390,Z1390⟩,⟨Z2300,Z6008,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6895,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R Z5057 u84 84) u86 86),Z694,Z694⟩,⟨Z1527,(R Z5552 u106 106),Z1527,Z1527⟩,⟨(R Z2505 u104 104),Z6328,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3268 63),Z7076,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R Z5704 u48 48),Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R Z6652 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R Z7395 u118 118),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34048 ok34048)
