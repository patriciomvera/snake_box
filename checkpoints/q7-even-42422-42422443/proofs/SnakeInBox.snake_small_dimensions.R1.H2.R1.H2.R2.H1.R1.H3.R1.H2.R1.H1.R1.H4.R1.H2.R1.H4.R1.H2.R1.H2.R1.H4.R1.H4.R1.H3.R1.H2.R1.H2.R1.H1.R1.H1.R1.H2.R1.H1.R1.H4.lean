import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1053944579064430763) (lf 136351656640566) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981902380739747986) (lf 1004417078058942514) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852679251) (lf 972870983906312228) (lf 7852679251) (lf 7852679251))) (node (node (lf 909820593553129611) (lf 7084324422609508073488) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133603213598867) (lf 138551351017536) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967257) (lf 1044957722653294666) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 7305793459875714990136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 712727) (lf 1277980) (lf 712727) (lf 712727)) (node (lf 106115557187741) (lf 74773166325768) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (lf 2105567)) (node (node (lf 1318945) (lf 8855220876281263800364) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 882810540257738772) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 972880879511109644) (lf 15906726091) (lf 15906726091)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 4094009357) (lf 123158187999296) (lf 4094009357) (lf 4094009357)) (node (lf 119311307530437) (lf 972882535221231672) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1098979471933243428) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 116557896908816) (lf 13892706439) (lf 13892706439)) (node (lf 16577388695) (lf 119860995244116) (lf 16577388695) (lf 16577388695)) (node (lf 16846119123) (lf 1044957723190165586) (lf 16846119123) (lf 16846119123)) (node (lf 9445854497302006923448) (lf 8560262128882793775160) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030733832) (lf 94569274638376) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 516155) (lf 1004418174752014344) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 7969930263337716285448) (lf 15906709733) (lf 15906709733)) (lf 8658067521)) (node (node (lf 1008911880453062800) (lf 8855301941074556616748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139655) (lf 1099000914557960212) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 846758097832935444) (lf 15906726061) (lf 15906726061)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 117661971955796) (lf 16040452239) (lf 16040452239)) (node (lf 14295802005) (lf 1004417079266902084) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982748884) (lf 936857579513495588) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114359947894926) (lf 117657408552976) (lf 114359947894926) (lf 114359947894926)) (node (lf 136352328261814) (lf 136355548954736) (lf 136352328261814) (lf 136352328261814)) (node (lf 2072789) (lf 1099005860212703327) (lf 2072789) (lf 2072789)) (node (lf 68727732084845) (lf 7969903274725300846660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 105564391079976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 14965571596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1958119) (lf 103358119837708) (lf 1958119) (lf 1958119)) (lf 17248821441)) (node (node (lf 126456052383878) (lf 100067235512366) (lf 126456052383878) (lf 126456052383878)) (node (lf 62128917192721) (lf 122609103093796) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 8560117993903508357140) (lf 16175194347) (lf 16175194347)) (lf 3522875))) (node (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834157) (lf 113261912113206) (lf 7583834157) (lf 7583834157)) (node (lf 135804116164807) (lf 1004417079401119814) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 1099008059235991588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 9298275985030361579536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 8855446079352376918102) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 7231790284410349322248) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224653501) (lf 8560226109981379395658) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 9298023796645367906344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 122609640030220) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 1062942977795899404) (lf 136905372803301) (lf 136905372803301)) (lf 3244301)) (node (node (lf 15637749897) (lf 123156980039726) (lf 15637749897) (lf 15637749897)) (node (lf 1080987069898670224) (lf 134153237332004) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584161873) (lf 7674755343157132083220) (lf 7584161873) (lf 7584161873)) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 113262180548666) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1044957721042681906) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 846774590507466788) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997286160605188) (lf 9150359758868735950864) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133053390676114) (lf 8265105220901695832128) (lf 133053390676114) (lf 133053390676114)) (node (lf 136904298930391) (lf 1099000918181838922) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283577) (lf 8707746009480191049784) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 123155772080156) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 860288693024784392) (lf 139100906021021) (lf 139100906021021)) (node (lf 133056612319460) (lf 7969822176946659196936) (lf 133056612319460) (lf 133056612319460)) (lf 2056415)) (node (node (lf 6509830173) (lf 113261241024556) (lf 6509830173) (lf 6509830173)) (node (lf 14027415749) (lf 1004411578487455764) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 936856480001851404) (lf 16846250187) (lf 16846250187)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 1687630) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416787) (lf 1062972119954849848) (lf 16443416787) (lf 16443416787)) (node (lf 13724936101522781798484) (lf 936852081955274788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973581) (lf 131951059927056) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 7674728343549600366652) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 94569274638376) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1044909887320743944) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 9002956938666584981512) (lf 15906676933) (lf 15906676933)) (lf 8657969249)) (node (node (lf 1315106069458231300) (lf 123156845821996) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131405532717255) (lf 122607492284452) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 1044916484390027284) (lf 16980517101) (lf 16980517101)) (lf 3326257))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 3154485265) (lf 138552693194836) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 1004421477313478724) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 972888576092618788) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 9150539936938691559502) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 666607512983797768) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619388) (lf 8707800059272789360708) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10477894764999764770828) (lf 123156577386536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 178127595151364) (lf 105015708942348) (lf 178127595151364) (lf 178127595151364)) (node (lf 1908841) (lf 114354578292748) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 2751766537) (lf 113261375242286) (lf 2751766537) (lf 2751766537)) (node (lf 12396716473473078771728) (lf 122609505796132) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943823) (lf 7305757411287486660628) (lf 16040943823) (lf 16040943823)) (lf 3506497))) (node (node (node (lf 92368641532038) (lf 6420223621556246741008) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583637521) (lf 9150593966940080570422) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061571222) (lf 1044943978019749958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 7969876238833885413418) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5704491029) (lf 92369446043676) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 9150666047623862812768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 801715503818375176) (lf 15101272225) (lf 15101272225)) (node (lf 16980549821) (lf 8707836094666878156880) (lf 16980549821) (lf 16980549821))) (node (node (lf 1564833) (lf 123156577386536) (lf 1564833) (lf 1564833)) (node (lf 126457663250566) (lf 127558314950668) (lf 126457663250566) (lf 126457663250566)) (node (lf 1117024664621465828) (lf 846777889042399244) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293461)) (node (node (lf 32438747504683) (lf 9150548926545760272430) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 860288695306485802) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 7969939277134040809492) (lf 132507192074449) (lf 132507192074449)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 123157785346106) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158341) (lf 1004406083345154104) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 846777889042399268) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 95667175669776) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 116562057658446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570708) (lf 1044949475577888848) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956185305) (lf 7969903268128231079992) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825377289) (lf 8265006121918684200988) (lf 3825377289) (lf 3825377289)) (node (lf 139100905906333) (lf 891817738707189768) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258181) (lf 7305793433487435923464) (lf 7047258181) (lf 7047258181)) (lf 1958111)) (node (node (lf 6509830161) (lf 138550008840236) (lf 6509830161) (lf 6509830161)) (node (lf 15906463941) (lf 972882532805312532) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 972891874627551244) (lf 1941613) (lf 1941613)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961386) (lf 1835104) (lf 129754989961386) (lf 129754989961386)) (node (lf 134704470319253) (lf 1004411581171810364) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 1062952873400696868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2214731789) (lf 9150404794865009737744) (lf 2214731789) (lf 2214731789)) (node (lf 8120705081) (lf 136353804124246) (lf 8120705081) (lf 8120705081)) (node (lf 16980336853) (lf 1062972122102333528) (lf 16980336853) (lf 16980336853)) (node (lf 16980598971) (lf 8707836083671761879100) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 9150359772062875484200) (lf 14698127515) (lf 14698127515)) (node (lf 4362575929) (lf 1062972116733624328) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 81366276538380) (lf 7449944167) (lf 7449944167)) (lf 17249050865)) (node (node (lf 15503581353) (lf 8855392013067104190508) (lf 15503581353) (lf 15503581353)) (node (lf 8191291231262545068174) (lf 107764957872164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 9002776801278559600660) (lf 139104127590573) (lf 139104127590573)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 7583686697) (lf 131956025983066) (lf 7583686697) (lf 7583686697)) (node (lf 103367511432038939215151126) (lf 1062957277017636932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1044949469739221028) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 8855391997673941401616) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 9150666037728258162766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 846751500762972168) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 8560262135479863541828) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (node (lf 14295801989) (lf 107758515421196) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487820840) (lf 134148203511820) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3318163)) (node (node (lf 57727112224777) (lf 123156980039726) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 118753631862820) (lf 14027448465) (lf 14027448465)) (node (lf 16040714415) (lf 8560136008302017871892) (lf 16040714415) (lf 16040714415)) (lf 3195205))) (node (node (node (lf 1812045835) (lf 92368640737296) (lf 1812045835) (lf 1812045835)) (node (lf 11216124825265393434640) (lf 8043744288718243676218) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332287348821) (lf 1062958370959122502) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 7231952437086679138354) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771907383428) (lf 8264916049926136627228) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 134155384815679) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 936823494652755976) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 9002984000946279481426) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 7896161319033439420456) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 134148203995148) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465768) (lf 972878680487821324) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3522841)) (node (node (lf 96218878664843) (lf 105565330604086) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668838203410) (lf 1004421475568648234) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 141303419314385) (lf 9002983966861419020308) (lf 141303419314385) (lf 141303419314385)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 113262583201856) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 1004413779926663224) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 945857082320945188) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 102264245534736) (lf 13892722831) (lf 13892722831)) (node (lf 12416639127) (lf 131955220676686) (lf 12416639127) (lf 12416639127)) (node (lf 1794139) (lf 1099000918584492112) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 8707800052675719594040) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330428900450144256008) (lf 136349911810076) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 9298023808194401632412) (lf 1004413776705437704) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693605) (lf 8707745983091911983112) (lf 7315693605) (lf 7315693605)) (lf 2105473)) (node (node (lf 15100813469) (lf 8855274919476792344620) (lf 15100813469) (lf 15100813469)) (node (lf 1941713) (lf 1062930883168428052) (lf 1941713) (lf 1941713)) (node (lf 139104396091627) (lf 1098997064119549964) (lf 139104396091627) (lf 139104396091627)) (lf 3162411))) (node (node (node (lf 107762072748165) (lf 3252619) (lf 107762072748165) (lf 107762072748165)) (node (lf 1433647) (lf 116562057658446) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 909834883244310596) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863588) (lf 972885277557686308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114909770817673) (lf 9150449830861283524624) (lf 114909770817673) (lf 114909770817673)) (node (lf 136902151184567) (lf 138553095848026) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843413) (lf 1062977068226936936) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 7969885260326791331908) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 95668786282536) (lf 14698111115) (lf 14698111115)) (node (lf 141300197728417) (lf 105013292728332) (lf 141300197728417) (lf 141300197728417)) (node (lf 16577798375) (lf 936830091722391564) (lf 16577798375) (lf 16577798375)) (lf 17249018081)) (node (node (lf 15503646895) (lf 9150593961442522431532) (lf 15503646895) (lf 15503646895)) (node (lf 1712209) (lf 108858027065380) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7453313349478921994260) (lf 1957999) (lf 1957999)) (lf 3277113))) (node (node (node (lf 2751602697) (lf 3506559) (lf 2751602697) (lf 2751602697)) (node (lf 4362444841) (lf 138554572243056) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748119) (lf 1099000917779185732) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 1062968266563715108) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 8855419019271705673744) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 9150593983432754987092) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1062924286097981448) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 9003074065242245660740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846764701413228692) (lf 7896071247040891846696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1468229559387799623) (lf 122608834625548) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13282196226605860028456) (lf 891806189405683724) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293449)) (node (node (lf 57728185999369) (lf 8855301942174068244526) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079633) (lf 127558314950692) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 7748515297854340235284) (lf 62129722695761) (lf 62129722695761)) (lf 3342661))) (node (node (node (lf 5033517067) (lf 9297915697060171284496) (lf 5033517067) (lf 5033517067)) (node (lf 1378164161762451474) (lf 119859653066816) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 8120901719) (lf 1004418179181199434) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 7231970454783723536440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954848892909928580) (lf 8855220867485170778140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311917) (lf 860268901815189512) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 1098953083654012936) (lf 942187) (lf 942187)) (lf 115457138689183988937637950)) (node (node (lf 1826967) (lf 8855446054063609479208) (lf 1826967) (lf 1826967)) (node (lf 1486246156383641610) (lf 122605478903828) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7315742763) (lf 891816085010481164) (lf 7315742763) (lf 7315742763)) (lf 3490077)) (node (node (lf 102816082649227) (lf 117659958689846) (lf 102816082649227) (lf 102816082649227)) (node (lf 133604958691475) (lf 1099000916034355242) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837136) (lf 846770192460890148) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162451))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 90117) (lf 90117)) (node (lf 1053937981860438154) (lf 138550679928886) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089988771796639890) (lf 1004418177570586674) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679219) (lf 1044928579017981988) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887652990688889487364) (lf 94567664025616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102266796662930) (lf 7896161332227578953792) (lf 102266796662930) (lf 102266796662930)) (node (lf 12691900407449987498068) (lf 1062960569982378058) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775325369) (lf 7674728341350577111096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 113260167282716) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 122604673597448) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 7453313342881852227592) (lf 1925351) (lf 1925351)) (lf 2105535)) (node (node (lf 270365) (lf 9297942734051098345516) (lf 270365) (lf 270365)) (node (lf 14698504331) (lf 1004410478975811604) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 1044938474622779404) (lf 15906726059) (lf 15906726059)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (node (lf 134704738771155) (lf 1004421476508172344) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 882808885621522468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119115) (lf 1062964968028889170) (lf 16846119115) (lf 16846119115)) (node (lf 9445854496202495295672) (lf 8707836081472738623544) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 6715389554328785485864) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 972882532000006152) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645)) (lf 8658034801)) (node (node (lf 1315075283132653572) (lf 9298023798844391161900) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 100949364644900102929465358) (lf 105014769303588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 882786895388770324) (lf 139104396091621) (lf 139104396091621)) (lf 3211569))) (node (node (node (lf 9666409158693288476679) (lf 3506553) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 1071961176664260750) (lf 119860995244116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 1004418178778546244) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 972886377069330468) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233928) (lf 123154966773776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136351858475176) (lf 138554572243056) (lf 136351858475176) (lf 136351858475176)) (node (lf 1745053) (lf 1099005867393450088) (lf 1745053) (lf 1745053)) (node (lf 70926889558125) (lf 7748569367438147846212) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143888187405) (lf 1376296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 105014769303564) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 107756703219724) (lf 16577781959) (lf 16577781959)) (lf 9482761497348356702400)) (node (node (lf 126456052433030) (lf 102266258800686) (lf 126456052433030) (lf 126456052433030)) (node (lf 1513271053890756686) (lf 114354578513956) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194343) (lf 8707691946493453205524) (lf 16175194343) (lf 16175194343)) (lf 3350935))) (node (node (node (lf 79174032212100) (lf 85771570872336) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583670289) (lf 119858981978166) (lf 7583670289) (lf 7583670289)) (node (lf 118211661586583) (lf 945864779774967878) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 7674674290458467172394) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 6346436651858344083484) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 9150593984532266614870) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471083827036192) (lf 7674512142180183867400) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050813) (lf 8707800062571324244042) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319067) (lf 113260972589096) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 122610042732556) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 1098971775351734284) (lf 132506789388457) (lf 132506789388457)) (lf 3293453)) (node (node (lf 128105521160329) (lf 131953073193006) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 134148203995172) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 7969930269934786052116) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369477) (lf 1062972119552196658) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 936846584397053988) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 9297933711458680799248) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620322962) (lf 8855401031261475225664) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136904298930389) (lf 1004418179583852624) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641238745) (lf 9002893914660080746552) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 131951865233436) (lf 14429642887) (lf 14429642887)) (node (lf 106115557073053) (lf 1004403881100640264) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069)) (lf 2023663)) (node (node (lf 270353) (lf 116559775957036) (lf 270353) (lf 270353)) (node (lf 1712331) (lf 1004413777510744084) (lf 1712331) (lf 1712331)) (node (lf 16846250155) (lf 972885277557686284) (lf 16846250155) (lf 16846250155)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 1736788) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 1098983324787834936) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 945859281344233508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973577) (lf 138548129792016) (lf 1140973577) (lf 1140973577)) (node (lf 3825655849) (lf 119861129461846) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 1044953867785855064) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 7969876248729490063420) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 7600833269868454576168) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1044957718224109576) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845)) (lf 8657969217)) (node (node (lf 1315106069726666756) (lf 131952938975276) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 113813078204559) (lf 105015708942372) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 1062930883167944724) (lf 139104396091565) (lf 139104396091565)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 7583686701) (lf 123159664394326) (lf 7583686701) (lf 7583686701)) (node (lf 48934106587207) (lf 1044942878508122180) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 1044946171204288548) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 8855364976076177129488) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 8265105228598277226574) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 74769206706184) (lf 794719) (lf 794719)) (node (lf 14020102025499227553852) (lf 9002947964452679057476) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799962132) (lf 131952670539816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221260487139332) (lf 122607894986764) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 66527500754985) (lf 118753161674764) (lf 66527500754985) (lf 66527500754985)) (lf 3227907)) (node (node (lf 7046766629) (lf 116559910174766) (lf 7046766629) (lf 7046766629)) (node (lf 1513271053890756624) (lf 115455096930340) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040943791) (lf 7453331363877431509012) (lf 16040943791) (lf 16040943791)) (lf 3522881))) (node (node (node (lf 92368641532036) (lf 92368640737296) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583834129) (lf 123157785346106) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061472918) (lf 1044943972181205062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 8707746001783609655338) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046450943836164) (lf 6420241642551826022428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 122604673818632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821457) (lf 828737101985251336) (lf 17248821457) (lf 17248821457)) (node (lf 16980484285) (lf 9002983999846767853648) (lf 16980484285) (lf 16980484285))) (node (node (lf 1826977) (lf 131952670539816) (lf 1826977) (lf 1826977)) (node (lf 126458200121478) (lf 129755190755340) (lf 126458200121478) (lf 126458200121478)) (node (lf 9150666052579048063144) (lf 882806686598234124) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326229)) (node (node (lf 10994736874783114616842) (lf 9150593962542034059310) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12470512453668972429395) (lf 882810541734133802) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 141303419347177) (lf 9002956945263654748180) (lf 141303419347177) (lf 141303419347177)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1004410481391730744) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 882806686598234148) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 8855220860888101011472) (lf 9731956875) (lf 9731956875)) (node (lf 11437512784544570728470) (lf 117661569302606) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 136354006221012) (lf 1044957723055947856) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956185273) (lf 7748569360841078079544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972860937) (lf 119857237147676) (lf 5972860937) (lf 5972860937)) (node (lf 864795044787617948) (lf 1004411577682149384) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258149) (lf 7674728314962298044424) (lf 7047258149) (lf 7047258149)) (lf 1958079)) (node (node (lf 6510092321) (lf 7084369473998944649260) (lf 6510092321) (lf 6510092321)) (node (lf 1941707) (lf 1004421474092253204) (lf 1941707) (lf 1941707)) (node (lf 68727060930605) (lf 1044949469739221004) (lf 68727060930605) (lf 68727060930605)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 15839109290) (lf 1966192) (lf 15839109290) (lf 15839109290)) (node (lf 14564368581) (lf 1044957721713770556) (lf 14564368581) (lf 14564368581)) (node (lf 136905641205973) (lf 1098981670956531748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5435957261) (lf 105562780467216) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 123159932829786) (lf 8120639529) (lf 8120639529)) (node (lf 14698586269) (lf 1098997069152944216) (lf 14698586269) (lf 14698586269)) (node (lf 16846315739) (lf 9002983988851651575868) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 9297933724652820332584) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 1098983321566609416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 828743699054886924) (lf 7986815079) (lf 7986815079)) (lf 17249050849)) (node (node (lf 12282306695) (lf 8855401020266358947884) (lf 12282306695) (lf 12282306695)) (node (lf 8781650092566125297806) (lf 107758515421220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 6936804515414115024916) (lf 15906676909) (lf 15906676909)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 4362461201) (lf 138553095848026) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215052822) (lf 1062957271447494724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 1062963868517138468) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 8265105194513416765456) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 8855401042256591503444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 882780298318807048) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 8707836088069808390212) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813397) (lf 9150404808059149271080) (lf 10805813397) (lf 10805813397)) (node (lf 125358554259588) (lf 122608700391436) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282160193960349040680) (lf 828755793682972684) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457287)) (node (node (lf 3825541129) (lf 131953073193006) (lf 3825541129) (lf 3825541129)) (node (lf 132506252353743) (lf 122610042732580) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 8707709960891962720276) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227973))) (node (node (node (lf 2885787659) (lf 8264898028930557345808) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161132302352) (lf 113262583201856) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 5973401685) (lf 1098987168514957382) (lf 5973401685) (lf 5973401685)) (node (lf 113643491687329514818043960) (lf 7969822200036403380274) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 954848892909928580) (lf 8855211860285916020764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311931) (lf 105012487356424) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 972852292208590856) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 8707908156658962727000) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 8265096200508301541416) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 134155384815628) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621449384) (lf 1062950674377408524) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375389)) (node (node (lf 129204361732267) (lf 1490998) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953392339) (lf 1044940128319766570) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014928) (lf 8707908119275567382548) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3244369)))) (node (node (node (node (lf 80273610948740) (lf 3162467) (lf 80273610948740) (lf 80273610948740)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (node (lf 64327403610133) (lf 936853738202202168) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 972878680487821348) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 105562780467216) (lf 11745222795) (lf 11745222795)) (node (lf 16577405111) (lf 136353267253326) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844703002650) (lf 1004421478253002834) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445854497302812360888) (lf 9002947957855609290808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573015638220111880) (lf 138548935098396) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1135011022429847708) (lf 936853734980976648) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549)) (lf 8658067577)) (node (node (lf 12953329809) (lf 9150422824656682041388) (lf 12953329809) (lf 12953329809)) (node (lf 1941701) (lf 1062972117538930708) (lf 1941701) (lf 1941701)) (node (lf 16175177963) (lf 1062977062656868364) (lf 16175177963) (lf 16175177963)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 119860592590926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307415701) (lf 1004413780731969604) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982863572) (lf 1044942872669356068) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 87970662170760) (lf 9298023783451228373008) (lf 87970662170760) (lf 87970662170760)) (node (lf 136901614297257) (lf 131956428636256) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980386005) (lf 1062977062656868447) (lf 16980386005) (lf 16980386005)) (node (lf 16846119099) (lf 8707755023276515573828) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 8855220874082240544808) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 122605478772748) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 1062930883167813644) (lf 15638257863) (lf 15638257863)) (lf 17249018049)) (node (node (lf 100067236446342) (lf 9298167914032467279916) (lf 100067236446342) (lf 100067236446342)) (node (lf 62128917192783) (lf 122608834625572) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 7674674278363839266836) (lf 7584211023) (lf 7584211023)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 6198808649475800924176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020234769) (lf 102266795671606) (lf 3020234769) (lf 3020234769)) (node (lf 135804250415303) (lf 909835989198389318) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 1098997064119549988) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 9150593946049359642640) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 8265123247394833252438) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 666607514057605128) (lf 1843297) (lf 1843297)) (node (lf 17249050869) (lf 7969903275824812474438) (lf 17249050869) (lf 17249050869))) (node (node (lf 778273) (lf 8265006128515753967656) (lf 778273) (lf 778273)) (node (lf 1468220762757849094) (lf 111063492804620) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803303) (lf 936842186350477324) (lf 136905372803303) (lf 136905372803303)) (lf 3326217)) (node (node (lf 10920940896786378424328) (lf 113261375242286) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15101206673) (lf 129755190755364) (lf 15101206673) (lf 15101206673)) (node (lf 7584194665) (lf 7969876226739257507860) (lf 7584194665) (lf 7584194665)) (lf 3162439))) (node (node (node (lf 11476787339) (lf 6420241635954756255760) (lf 11476787339) (lf 11476787339)) (node (lf 1378164162030886930) (lf 123158187999296) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 66526963769429) (lf 1004421477716131914) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554777) (lf 7969840217733447778360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 116558702747780) (lf 100066027552796) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723839311901) (lf 666607518017028104) (lf 68723839311901) (lf 68723839311901)) (node (lf 1594336947366314084) (lf 7674611221371986198536) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2105595)) (node (node (lf 1564815) (lf 9298239969427482083368) (lf 1564815) (lf 1564815)) (node (lf 1486246157188947978) (lf 1004396185324437524) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7181262891) (lf 909830483788398604) (lf 7181262891) (lf 7181262891)) (lf 3522845)) (node (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 1004410480989077554) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 882798990016725028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 1053944578930204810) (lf 105565599039546) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1089990970819895442) (lf 1004421476105519154) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7986896979) (lf 1062942977795899428) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887652997286160605194) (lf 7822194185559232315408) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133053390700723) (lf 8265096213702441074752) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709622509781) (lf 1062972121162809418) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956283625) (lf 7748515317645549535288) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 116558702215196) (lf 12282159251) (lf 12282159251)) (node (lf 103916399599773) (lf 860285394489851912) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887)) (lf 2056439)) (node (node (lf 2214830097) (lf 105564659515436) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 891817739512496148) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1062952873400696844) (lf 16040943819) (lf 16040943819)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 136352327729216) (lf 7315234829) (lf 7315234829)) (node (lf 119311307530389) (lf 1044940129259290680) (lf 119311307530389) (lf 119311307530389)) (node (lf 112434676557187077582389332) (lf 891816085010481188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1062972121699680338) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 9002983986652628320312) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 6862963506918730334248) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1004421473286946824) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477)) (lf 8658034785)) (node (node (lf 1315106069726691365) (lf 116559775957036) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 100949364644900102929432590) (lf 122606955348004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 936830091722522644) (lf 16175177957) (lf 16175177957)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 3154485289) (lf 123159530176596) (lf 3154485289) (lf 3154485289)) (node (lf 134704470204565) (lf 972885277557686335) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 1062958370958917668) (lf 8121147447) (lf 8121147447))) (node (node (lf 114359947894920) (lf 131951059927056) (lf 114359947894920) (lf 114359947894920)) (node (lf 1116998273120780456) (lf 7896161339924160348238) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072733) (lf 1099008059235991647) (lf 2072733) (lf 2072733)) (node (lf 68727329366077) (lf 7969930296323065118788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 116559507521576) (lf 33537050976269) (lf 33537050976269)) (node (lf 178127595274309) (lf 122606955347980) (lf 178127595274309) (lf 178127595274309)) (node (lf 2023655) (lf 108856349065228) (lf 2023655) (lf 2023655)) (lf 3162371)) (node (node (lf 1384489) (lf 105564793733166) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 114362027737124) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194319) (lf 9002839851673342902292) (lf 16175194319) (lf 16175194319)) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 9150287701274697891856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362412049) (lf 123157516910646) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571270) (lf 1004418178912763974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 7969822195638356869162) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946329107) (lf 6420223628153316507676) (lf 1946329107) (lf 1946329107)) (node (lf 7010609527555859234970) (lf 9150666042126304673878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272273) (lf 7748299118475156291592) (lf 15101272273) (lf 15101272273)) (node (lf 16980549869) (lf 8707836091368343273546) (lf 16980549869) (lf 16980549869))) (node (node (lf 1319063) (lf 116559507521576) (lf 1319063) (lf 1319063)) (node (lf 126458200178887) (lf 127556167467020) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835899561) (lf 846774590507466764) (lf 136904835899561) (lf 136904835899561)) (lf 3326221)) (node (node (lf 127555698237576) (lf 136351119769646) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 134155384815652) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 8560226080294565445652) (lf 132507192107241) (lf 132507192107241)) (lf 3293515)))) (node (node (node (node (lf 1161938600137375748) (lf 3375457) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4094009387) (lf 117660227125306) (lf 4094009387) (lf 4094009387)) (node (lf 64327403610195) (lf 1098976173398679602) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1044932977064558628) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 95667175669776) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 8855446067257749012544) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 972891881539829840) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238713) (lf 7969885253729721565240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 138548935098396) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472877) (lf 882810539452432392) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 8707691939896383438856) (lf 7315726437) (lf 7315726437)) (lf 2023647)) (node (node (lf 532513) (lf 123156845821996) (lf 532513) (lf 532513)) (node (lf 15906513099) (lf 1004417076045676564) (lf 15906513099) (lf 15906513099)) (node (lf 15772246187) (lf 1062957271447273484) (lf 15772246187) (lf 15772246187)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884139) (lf 1753174) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470319301) (lf 1098979471933562936) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 972880879511109668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140957193) (lf 7084369458605781860368) (lf 1140957193) (lf 1140957193)) (node (lf 8120639543) (lf 123159664394326) (lf 8120639543) (lf 8120639543)) (node (lf 1843419) (lf 1044957723592818776) (lf 1843419) (lf 1843419)) (node (lf 16980599027) (lf 7969930291925018607676) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 8264916056523206393896) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 1062954524547579912) (lf 1564847) (lf 1564847)) (node (lf 1099008067021611204) (lf 8707836055084459556872) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 8657838145)) (node (node (lf 12282355881) (lf 136350985551916) (lf 12282355881) (lf 12282355881)) (node (lf 131405532684431) (lf 122607894986788) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 1098959680723779604) (lf 16175177901) (lf 16175177901)) (lf 3277107))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 4362461225) (lf 131955757547606) (lf 4362461225) (lf 4362461225)) (node (lf 47834326425623) (lf 1044942872669577284) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 1062960569982205988) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 9150512881256066826256) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949019) (lf 9150548944137946316878) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 765686706262343688) (lf 778331) (lf 778331)) (node (lf 14020102025498824900668) (lf 7969939303522319876164) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10478020867438799962124) (lf 138549740404776) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459221260487139332) (lf 105015977410572) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 66528037642281) (lf 127550328438796) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 31338833158153) (lf 117659421818926) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206735) (lf 122609640030244) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 7674692292762348781588) (lf 16040911055) (lf 16040911055)) (lf 3547567))) (node (node (node (lf 1138699) (lf 6862945479326081286160) (lf 1138699) (lf 1138699)) (node (lf 11215908652483279650832) (lf 131953878499386) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9076798001593970114710) (lf 1044957722384859206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 7674737340853250474026) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 14965792804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 846751500763168776) (lf 15101206689) (lf 15101206689)) (node (lf 9445872513900345131196) (lf 8707908152260916215888) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269911) (lf 136350717116456) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442438) (lf 129749620613132) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080992019110461608) (lf 891813885987192844) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424537)) (node (node (lf 10994736881380184383498) (lf 9150666020136072118318) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12470404365078758055954) (lf 891817740988891178) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 132507057856721) (lf 8560262109091584475156) (lf 132507057856721) (lf 132507057856721)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 138550948364346) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158293) (lf 891817741928415288) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 891813885987192868) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 9150368766067990708240) (lf 9731956871) (lf 9731956871)) (node (lf 12416639155) (lf 119860592590926) (lf 12416639155) (lf 12416639155)) (node (lf 136354476007638) (lf 1062963874087403600) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956054201) (lf 7969930289725995352120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5973155861) (lf 123155772080156) (lf 5973155861) (lf 5973155861)) (node (lf 1135012671898730668) (lf 909832137216704520) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852630117) (lf 7748515291257270468616) (lf 7852630117) (lf 7852630117)) (lf 1827007)) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 1712325) (lf 1044916484390510612) (lf 1712325) (lf 1712325)) (node (lf 13429734148749317144620) (lf 1062963868517138444) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961386) (lf 2031736) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443449557) (lf 1004411581708681284) (lf 16443449557) (lf 16443449557)) (node (lf 139104664461525) (lf 891820483057057828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957257) (lf 8265006115321614434320) (lf 5435957257) (lf 5435957257)) (node (lf 11511308769138242404392) (lf 131956025983066) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2072795) (lf 1098997064119607384) (lf 2072795) (lf 2072795)) (node (lf 16846315707) (lf 9003056046445689634876) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 95668786282536) (lf 14698111123) (lf 14698111123)) (node (lf 106115557171361) (lf 1098953083654496264) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 846758097832804364) (lf 7047274567) (lf 7047274567)) (lf 17249050817)) (node (node (lf 15503646889) (lf 8855419034664868462636) (lf 15503646889) (lf 15503646889)) (node (lf 8781650092566125265038) (lf 122608700391460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 7231952420594004721684) (lf 16980484269) (lf 16980484269)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 7583834159) (lf 131956428636256) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748167) (lf 1062972120760156228) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1098992666072973348) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 8855401004873196158992) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 8265123246295321624660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 936823494652559368) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 9002983993249698086980) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (node (lf 1630279) (lf 108864469516300) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 846770192460890124) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178761)) (node (node (lf 7046897705) (lf 138550143057966) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573265) (lf 127556167467044) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 9002857866071852417044) (lf 1974385) (lf 1974385)) (lf 3260741))) (node (node (node (lf 5033271307) (lf 8855193839290336739344) (lf 5033271307) (lf 5033271307)) (node (lf 11216124835160998084624) (lf 116561118134336) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 66526963769431) (lf 1099000917913403462) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 7674728338052042227762) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 116558702747794) (lf 95667980976156) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570860061) (lf 74773166129160) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1044909887320260616) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 9003056061838852423768) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 8265105207707556298792) (lf 1237135) (lf 1237135)) (node (lf 1486246157188972619) (lf 105013292859412) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1925227) (lf 1098979471933243404) (lf 1925227) (lf 1925227)) (lf 3391773)) (node (node (lf 102815948431499) (lf 113261912113206) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092925651) (lf 1062942977796333610) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 9003074038853966594068) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3293521)))) (node (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 117660629778496) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 1004417078461595704) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1044936275599491108) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 1179664) (lf 13892706443) (lf 13892706443)) (node (lf 12282388631) (lf 138552290541646) (lf 12282388631) (lf 12282388631)) (node (lf 12765696389844702937114) (lf 1044950575089516626) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445854497302812229816) (lf 7969939296925250109496) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028833030750228) (lf 8043744272225569259548) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1135012671898615964) (lf 1004417075240370184) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852564517) (lf 7674755336560062316552) (lf 7852564517) (lf 7852564517)) (lf 8658067569)) (node (node (lf 15100813457) (lf 105564659515436) (lf 15100813457) (lf 15100813457)) (node (lf 129756332376260) (lf 1098983322371915796) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507057873069) (lf 1099008059235991564) (lf 132507057873069) (lf 132507057873069)) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 123159127523406) (lf 11745452175) (lf 11745452175)) (node (lf 134704738771093) (lf 936856480001851455) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027414004498644) (lf 1062957271447273508) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 936836693155233928) (lf 113259361976336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136902151184553) (lf 136354475212896) (lf 136902151184553) (lf 136902151184553)) (node (lf 2072801) (lf 1062977070374420584) (lf 2072801) (lf 2072801)) (node (lf 9298289549712696230074) (lf 9002902928456405270596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 100066832859176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 12818087948) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908967) (lf 93461307228172) (lf 1908967) (lf 1908967)) (lf 17248952545)) (node (node (lf 126456052433064) (lf 9150666019036560490540) (lf 126456052433064) (lf 126456052433064)) (node (lf 53331750412305) (lf 111063492804644) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 7748461254658811691028) (lf 7584210991) (lf 7584210991)) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 6346382602065745772560) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583670313) (lf 105565330604086) (lf 7583670313) (lf 7583670313)) (node (lf 119311441649815) (lf 909835982755938374) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 1062977062656868388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 9150666003643397701648) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 9150566962934502342742) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738332016672) (lf 6789068426640514777096) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304224719037) (lf 8707836089169320017990) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 8855301938875533361192) (lf 221207) (lf 221207)) (node (lf 1468229558850871302) (lf 122609103093772) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789404841) (lf 972870983906312204) (lf 132506789404841) (lf 132506789404841)) (lf 3178765)) (node (node (lf 12416524425) (lf 116559910174766) (lf 12416524425) (lf 12416524425)) (node (lf 16174948497) (lf 129749620613156) (lf 16174948497) (lf 16174948497)) (node (lf 7584194641) (lf 8707745989688981749780) (lf 7584194641) (lf 7584194641)) (lf 3211591))) (node (node (node (lf 11476885643) (lf 94567664025616) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 131954281152576) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288981) (lf 1044946177043005514) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554745) (lf 8560136028093227171896) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 1004384089891045384) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 6789203534629336137736) (lf 1892581) (lf 1892581)) (lf 2105591)) (node (node (lf 1826959) (lf 95669054717996) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 860288693830090772) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 936852081955274764) (lf 16040960235) (lf 16040960235)) (lf 3359007)) (node (node (lf 129204361715851) (lf 123157516910646) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092909203) (lf 1004411580500721714) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011597586640) (lf 891806189405683748) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3293523))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 90119) (lf 90119)) (node (lf 1053944579064422538) (lf 1523770) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970954113170) (lf 1044940128856637490) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8255332435) (lf 1098971775351734308) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887652997285959254020) (lf 8855211853688846254096) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133053122240658) (lf 8043744292016778559552) (lf 133053122240658) (lf 133053122240658)) (node (lf 136903762043093) (lf 1098989367538212938) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956283609) (lf 7969876246530466807864) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021037) (lf 1004400582565707784) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 7748461248061741924360) (lf 1990891) (lf 1990891)) (lf 2056431)) (node (node (lf 4362346525) (lf 1409068) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212746) (lf 891794096455729172) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943787) (lf 1098981670956531724) (lf 16040943787) (lf 16040943787)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 138551351017536) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916741) (lf 1044957721445335096) (lf 14295916741) (lf 14295916741)) (node (lf 13724918087124272316500) (lf 909830483788398628) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 136353669906516) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 1098993770618060882) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8707908139066776682552) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 7084324435803647606824) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 1044940126038065160) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 8707809033486695284744) (lf 16443613413) (lf 16443613413)) (lf 8658034753)) (node (node (lf 10773348923201055662084) (lf 117659287601196) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 131405666967751) (lf 105015306240036) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 972858889278357524) (lf 132507057823917) (lf 132507057823917)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 4362461229) (lf 131955623329876) (lf 4362461229) (lf 4362461229)) (node (lf 9002984002601856041108) (lf 972885278027612228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 936859778536783908) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 136352328261800) (lf 8855392031758801862734) (lf 136352328261800) (lf 136352328261800)) (node (lf 1135030266031145116) (lf 1099008066416705644) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 14020102025499227619436) (lf 8560226106682844512324) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 85835946946058649289785356) (lf 117659019165736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178126521409540) (lf 122607492284428) (lf 178126521409540) (lf 178126521409540)) (node (lf 1892551) (lf 111055640756236) (lf 1892551) (lf 1892551)) (lf 3187075)) (node (node (lf 3825541157) (lf 1425454) (lf 3825541157) (lf 3825541157)) (node (lf 1513271052884099088) (lf 114355585286180) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 7231970434992514236436) (lf 16175194287) (lf 16175194287)) (lf 3440961))) (node (node (node (lf 92368171745412) (lf 6346436645261274316816) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834153) (lf 131953610063926) (lf 7583834153) (lf 7583834153)) (node (lf 8191327264458147414166) (lf 1004421477447696454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 7674728333653995716650) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5704425491) (lf 92369446043676) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150620029098) (lf 9150593986731289870426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 9002677715489687502856) (lf 17248821465) (lf 17248821465)) (node (lf 139104664527037) (lf 8560262142076933308496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 117659019165736) (lf 1319055) (lf 1319055)) (node (lf 117661570228358) (lf 127550328922124) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803241) (lf 1062947375842476044) (lf 136905372803241) (lf 136905372803241)) (lf 3277077)) (node (node (lf 1400875) (lf 8265105211006091182126) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1004400584847409194) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107217) (lf 8707800032884510294036) (lf 132507192107217) (lf 132507192107217)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 119859250413626) (lf 3020251149) (lf 3020251149)) (node (lf 48933972369429) (lf 1099000916571226162) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 1062947375842476068) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 7084333429808762830864) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796951) (lf 9298239982621621616704) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687700) (lf 1004421478118785104) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905641107641) (lf 9002902921859335503928) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870385950048390) (lf 105563585773596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472861) (lf 1004410478170505224) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 9002839845076273135624) (lf 7852597349) (lf 7852597349)) (lf 2023615)) (node (node (lf 794657) (lf 131952938975276) (lf 794657) (lf 794657)) (node (lf 1663173) (lf 1004418175557320724) (lf 1663173) (lf 1663173)) (node (lf 9224444023324234301610) (lf 936859778536783884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 12617883818) (lf 1785946) (lf 12617883818) (lf 12617883818)) (node (lf 117112149942421) (lf 1099000916973879352) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 1044938474622779428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361882121) (lf 100065222246416) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 131955757547606) (lf 4362543145) (lf 4362543145)) (node (lf 1794261) (lf 1062968266563772504) (lf 1794261) (lf 1794261)) (node (lf 16980599019) (lf 8560262131081817030716) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 8855211866882985787432) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 1062924286098661384) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 9003074032256896827400) (lf 1892455) (lf 1892455)) (lf 17249050873)) (node (node (lf 11745435783) (lf 138550008840236) (lf 11745435783) (lf 11745435783)) (node (lf 8781650092566125297862) (lf 122608163455012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 6789167512429386874900) (lf 16980484325) (lf 16980484325)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 3154452497) (lf 123159932829786) (lf 3154452497) (lf 3154452497)) (node (lf 65426780905495) (lf 1044957722250641476) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 972891874627551268) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 8265096187314162008080) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 9150593980134220103758) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 828737101985054728) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361557) (lf 7084369471799921393704) (lf 10537361557) (lf 10537361557)) (node (lf 15369674949) (lf 107764957872140) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044900) (lf 129749620129804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3285391)) (node (node (lf 57728185999397) (lf 119858445107246) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174948559) (lf 118760074313764) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 7969840197942238478356) (lf 16040911023) (lf 16040911023)) (lf 3178821))) (node (node (node (lf 1006739467) (lf 7084306408210998558736) (lf 1006739467) (lf 1006739467)) (node (lf 11216124835161132335144) (lf 136351925076026) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1777753) (lf 1062958376529264710) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 9002983978956046925866) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 122608834625599) (lf 1548349) (lf 1548349)) (node (lf 9445746397715736690848) (lf 882780298319003656) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1056887) (lf 9003056057440805912656) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 138549740404776) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 129757338238988) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 936849882931986444) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490073)) (node (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512451469814947858) (lf 1004418177033715754) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 141303419347153) (lf 8707836061681529323540) (lf 141303419347153) (lf 141303419347153)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 1572928) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610181) (lf 1004411580903374904) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 936849882931986468) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 100065222246416) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 123159127523406) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007636) (lf 1062972121565462608) (lf 136354476007636) (lf 136354476007636)) (node (lf 136904835801273) (lf 8560226100085774745656) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5973155849) (lf 131951865233436) (lf 5973155849) (lf 5973155849)) (node (lf 1135012671898730652) (lf 909801897895477256) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637)) (lf 9445859000902036996286)) (node (node (lf 12953329821) (lf 7084387488397454164012) (lf 12953329821) (lf 12953329821)) (node (lf 15906513093) (lf 1044957719029415956) (lf 15906513093) (lf 15906513093)) (node (lf 13429788191944845590572) (lf 1062968266563715084) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 15839232173) (lf 2064508) (lf 15839232173) (lf 15839232173)) (node (lf 14564368533) (lf 909834889686761540) (lf 14564368533) (lf 14564368533)) (node (lf 9298276040563618513108) (lf 936856480001851428) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059465) (lf 8855301925681393827856) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288719529) (lf 136354072559706) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794205) (lf 1099000919121363032) (lf 1794205) (lf 1794205)) (node (lf 16846250203) (lf 7674737355146901635140) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 7084333443002902364200) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728441) (lf 1099000913752653832) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 882786895388639244) (lf 16040927463) (lf 16040927463)) (lf 17249018097)) (node (node (lf 12282355847) (lf 8855446056262632734764) (lf 12282355847) (lf 12282355847)) (node (lf 8781650092016033906830) (lf 108864469516324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 7305739396888977145876) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 7583686673) (lf 138553498501216) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415315) (lf 1098986069003329604) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1044953867785797668) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 9150548910053085855760) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 8855446078252865290324) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 972852292208394248) (lf 1827031) (lf 1827031)) (node (lf 16980598973) (lf 8707908145663846449220) (lf 16980598973) (lf 16980598973))) (node (node (lf 12684861589) (lf 105564391079976) (lf 12684861589) (lf 12684861589)) (node (lf 56630687948871) (lf 108858027065356) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 882798990016725004) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211529)) (node (node (lf 7046766601) (lf 105564793733166) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595473) (lf 127550328922148) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211049) (lf 7674728321559367811092) (lf 7584211049) (lf 7584211049)) (lf 3293509))) (node (node (node (lf 5033287691) (lf 9150341744470226436112) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1004417079669555274) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955257345633878072) (lf 7969876243231931924530) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 116558232961156) (lf 95667980976156) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738221912093) (lf 122604673400840) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 1062924286098178056) (lf 942183) (lf 942183)) (node (lf 974943) (lf 9003074076237361938520) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 8855401018067335692328) (lf 1564823) (lf 1564823)) (node (lf 1486237360290619402) (lf 81370236092436) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7315742795) (lf 882808885621522444) (lf 7315742795) (lf 7315742795)) (lf 3440925)) (node (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211795902611) (lf 1062972119015325738) (lf 118211795902611) (lf 118211795902611)) (node (lf 1085498367919587536) (lf 828755793682972708) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3342673)))) (node (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 119859653066816) (lf 7315234853) (lf 7315234853)) (node (lf 14564368595) (lf 1004418177973239864) (lf 14564368595) (lf 14564368595)) (node (lf 9224480056519836713138) (lf 1062950674377408548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 113259361976336) (lf 11745222791) (lf 11745222791)) (node (lf 16577388723) (lf 117661971955796) (lf 16577388723) (lf 16577388723)) (node (lf 14698569931) (lf 1044950569250971730) (lf 14698569931) (lf 14698569931)) (node (lf 9187586568371679461560) (lf 9002956965054864048184) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330573028833030750216) (lf 6420241649148895789096) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 532543) (lf 945830694914506760) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 7969903241739952013320) (lf 6778560549) (lf 6778560549)) (lf 8658067553)) (node (node (lf 15101075617) (lf 8265006130714777223212) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1098959680724262932) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 828743699055018004) (lf 139104127639725) (lf 139104127639725)) (lf 3506479))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 16040452267) (lf 138552290541646) (lf 16040452267) (lf 16040452267)) (node (lf 16443416773) (lf 936856487451033668) (lf 16443416773) (lf 16443416773)) (node (lf 1135041812513980628) (lf 1098986069003108388) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114358941237384) (lf 116557896908816) (lf 114358941237384) (lf 114358941237384)) (node (lf 105565532897448) (lf 138553498501216) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843357) (lf 1099005865245966440) (lf 1843357) (lf 1843357)) (node (lf 2072701) (lf 7674755369545411149892) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 6375637004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 101158828146700) (lf 16040911047) (lf 16040911047)) (lf 17248952513)) (node (node (lf 126455515512966) (lf 9298239971626505338924) (lf 126455515512966) (lf 126455515512966)) (node (lf 62127843434513) (lf 111057050353700) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 7969822183543728963604) (lf 7449927727) (lf 7449927727)) (lf 3506491))) (node (node (node (lf 92918464454789) (lf 6420169578360718196752) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362444817) (lf 9150449851752004452406) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415255) (lf 1004413780866187334) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 1099005860212703268) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 9298239956233342550032) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 9298140915524447191126) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 6936642379230459625480) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050861) (lf 7969930299621600002122) (lf 17249050861) (lf 17249050861))) (node (node (lf 778267) (lf 9150449844055423057960) (lf 778267) (lf 778267)) (node (lf 1468229559387742214) (lf 114362027737100) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835915945) (lf 1044928579017981964) (lf 136904835915945) (lf 136904835915945)) (lf 3195149)) (node (node (lf 15637881001) (lf 119858445107246) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353681) (lf 129757338239012) (lf 132506252353681) (lf 132506252353681)) (node (lf 8657969257) (lf 9002893894868871446548) (lf 8657969257) (lf 8657969257)) (lf 3342663))) (node (node (node (lf 13624500363) (lf 6862963493724590800912) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 136352327729216) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 1044946171204460618) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 9002857885863061717048) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 450583) (lf 105563585773596) (lf 450583) (lf 450583)) (node (lf 106115557187757) (lf 105012487553032) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349)) (lf 2105583)) (node (node (lf 8191210140627507527822) (lf 7084333445201925619756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 1004403881905946644) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 945859281344233484) (lf 16846266603) (lf 16846266603)) (lf 3408159)) (node (node (lf 837765199746654346) (lf 131953610063926) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970954121427) (lf 1004413779524010034) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1990771) (lf 936842186350477348) (lf 1990771) (lf 1990771)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p30986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37626f4cde9082a10446ed4de99bd210747665013a0260abc1538950a02729741558956a023024c0bf500f8a4215ba806c72508f6400c0c4881902961dee3e6877a89c7132c271500b806a0d4a804c53d0add401e2e185c10a114016408883f908220fa801c4cb0312137a4a7c2b305620ab44a74ed58a7a15aa767c0c50f9d377e6ef8ed5081e3b3a800c4d71e1e3fe432b846a94bf2e84654841318b1257e2c6850885d30ca4174495392be0abc153895292bf257c1558a5e9fff03542024ffd9fea3fe27fdc4d709a612427fcc04903813fde26a84d707fd3fd62a285410e2d3fce0f782e69fe303542014fef8d620ba27c8c7311f213fb6410875990161d627f5c03300cd3fa629d83689fcf14f40de42eb86520baa7f2c3290d620baa7f1c58d00fe08127f0c19501813f7e193819706753f7628885549fb721a4437825510e93f662e785cb0a1107b603981ec9faf11e423b8abc86831d041a04fd58a220d2a7e9cf250eb93f4605980b5199d28067e889f1056228027e8c2a7144b0ab45124fcf8e0a1bec3504fcd8652183c30982ec9f9700ac1a6c51706991f5e40587d68ed3202c3b44fc98566189a7e3c5270dce18e27e2c6e9086a18ea7e1c7d90ed71f0c3b54fc18a06141435e4fbf89fe140435e4f0f8a8e3c3a7dec5210a7a1ab27ddc47b09bd3ee63a0819f067d3ede04b80c0861f0c3c7dac735067d1c8639083329f67066c19f4fb18a2e0d223fdc5150ff53ebe356872f0e2d3eb626c84d706d913be3a084ee9f571a0434987168f5701e40f540c5908e1eaa05fc0c502ce02fa7d4c25104ce223a277c4d3033e13ba71fce3f0a3a146476c4e3f9c7a145471f4fa781be101a148c32305211d363a687d09f4b00941a44fa3852a3c3a7d0c80f0eeb21343ba4f9f89023362356c6af0d5a14227cec3270e760ae41a04f9b864e0d027ccc19b01891276093849c8767136405183b29f2f025c05f4f958f92205640b88149f270ca435c8f918b821c5a7c7c4d506521aec38b4f8d833e0d027c5c61d01be0a1a7c1c0971f03066c05d4f7d883a03240754f618a2606a2413c1a70eaf016c3a8c78b0e9b21243ab47478b8e17e2351c6a31d42149474385230a423a8c3a38d708d47209c6848e1b03a23df428586a30a523a8c7b081a70f1a1d343b087511d2235c403a8083015e3d12351c8271a12386c0e88f7d0a1606a44138d091d0e3df42858f728d3f1a8c37e869e9efb008c70d47518ea20e3c7434f6f9eee1e323a8cf550fae1d443c888271a12142c70d8f6583a206a27aac50b06913c6e0e881a69ccb007c0578082904f209c751850b0a523a1c7aa87d70ea21e4470d8f7d1f05209e70d8591104e3dbc2a4852d1e3639927afc4fb1046211c40d4f1b8aee3c6a732c8271d2235c403f8e650af23d842858f5f1eca1e32413ce1b1f023a1c28585291d46209c6b88f6d80523db2413c78d0e9a209c1ca838f1ae23a547488f8984563e1e2ec8f858aee16527c0ce1b00623dbc752850b1f0200cc6df8f851ea53e0670d803100923dbc752850b00363e047c2c7d70ea21e447c1c1cb03513e067a9834d1b7e104406a8e9c9eff15e410c85949efb14a470d80311d0d3dee16d817e9ef31f4c7bbc839104d3dd62ed85529edf142c2958e1b1d0e00c47b78f738f223dc63a887d706913dbe70d852b1d0e00c428587e11c36149c7b08ea28fc3072c0d347479c3608ac0148ea50a1606ac28585010f121e443a387510fc21f5c1a68f53081210446df8e9d01aa101424c849f1d2201d42bb837a9edb08ac0d54f6b8cb604341514f69893e10127b3c7e1108e1f3a7b2c74d104e3d727b1c0ad1a113d7e70d802903553c6e2948ea31c363d842928ea10a1613f403683951d2a17647af85951e360de27b0c22b1ae13d7e00a839f07420da47464f5d8bb616527adc0150022018a7acc02b04263d5e28f81a69eab0d240158d709ea7146c0178f51883a0d327a7c5eb0bca1c5a7a6c415019603aa7a5c51d03553d2632d810d08d13d1e0c4816109be1df442a880c8ecf03ac3c7882d0ecd3d161ca8e949e8719e434287169e830404321811f0cea3cfe3b7881710853cf621e80f49e770f3c79cc5c50bf1336619180ff0c8a0a4c33a80fb8f62215441d40f581f6004c07a406b80d6087c10e8cd880d7332c1128cf680d301ac00780689e6f134c2774f358cfe1a4438b4f338a7a077c798c2991e5f01440e045fd81a203c22fbc5f70dfe17f2068c0d1019e05fa1d9c5d107653cb619682429e5713642e883b69e53000c78e4f1989b20eca3cccf190f313c9e42387e08fb71d1c3ed4f25908e1e623eec7dd0fc53c8e2bc81ea8ff71b142cb474f8e9e1fea790c0011e3f14d41ae481f8aaa1d263a4881e8f5b1d3c3d647dd8e921f7278ec57706f13c6e3f08f19908e208a3f2c7510fc93c5e21d83529e2b041c085801a9e270424082801a867f0c9c19f4f118bf214842fd4f0f80aa0702786c4d5079e0df41d94f0b8602065c19f4f0981a60a1a320c05d00be006a31dc6410a0218ea6b0c21f043a082c6b04f079cb208946a54f059cc208946a84ea78bc217747534f03852a0b02780c50504fe070a77fc7030df604bc1744efd809a01440bf4efb88320d1a664cefb1992007c0118d3099933bec66d802919913bee0108027005a332a77cc1930665) (ReplayFast.packedGroup 6 0x20ba854c329025e05fa815c73f1e752b4637d86b50d723c442844acf9e0240aa466c8cd15d223741de8ad0919b23341e083bf159d233646d83bb11993df62e880a307692a6e08190c28eef42a41a447738b06080a3a9c20300f603022b9cabd0ae3231c1de8a9a830b0c442da8236828f04bc7f741198ae213f42b940ab899611dc0808f7d09c502a60928321030a02ac0a380a9015a1d4c3b6811881571ddc3b9876d0e9602ac08c50cf8a4e18e2866c58b0409432e35386ca8f7f1efc0a550c98066018a3f4c3a30fd2204a364c18f0d913e7e086846a8d9311f426f8f9f0d91431e1a880389f531c7c7d450c5835e06dc1614fc78c263f1a861c649052143061d98fe3202d42fe40684e0a17b00cc03190bb802e03c23f6c77d0fd91efe3bc87be8f3b1ef43ce477f8efe052a85cc51106911dee3bd86c8a16f07c479650b58a8e01541b5507985fe41e2859c1ef202f028c80b50b180ea00ac857c349215b020c855c7650fb142a62aa90a78e921f42852c3930bf14236194908ca14700cc022801aa1433e7c26f509f8b5617e2090c18908fa03a4090900284fb07d413e509d8b5a08da84dd05f069537a639e8de8a0f71cc42d58746a0f341ec0f7833f02c6059c83c50998e0e415a13ec27d0035425e39f8fb2825704ac0968640a0eb049483a5095825604b400d507585ea41d2849c0ff023d3ed60cd8fb4a0570a741434121a0560482848c7651055423e3298716a11b1ad417486178c2e1c5a845c19721131cfc19f50878aaa42163a4878aa1071f24840c81509c541fe0c2907d029b0bd40a6507d8e3e138283dc1ef0df61bfc175816f20ad41e682b870705d541de09290758d520b4a839c583040141c62958352a0df08746ad506d8e7e17ea835c43309191fae3f586f88f0f1e1c4008452a0d3138c815811ea0cf1d24412504989ae4122832c51f20c700c41a290618352417e3c987d8a0bb0f643a3505580be02fa81bc333206e047a4a9c6bb0955191e2d385088b7f415423641eb8b5a17da0a6c6a9024a0c8438f81890996203440787bb0eea207416982d10296053436586c912a601cc2bc8603019216544118f25018a1e0c0f582790c8e16fc3c2505b8d6a04cc14082eca0b3025c82bc1ef1e5941567c582ec8eff1dd43bf4851870e0e723bdc77b10a1414e1038232a0a3079c119504f812e3f82826c049037d412e04c80c09f533ea427050498cb61c5a823c53d037d41162dd83a2a08714641158f6d1ede165a820c37d07652026074814a8ee31dc4404503f812e3cb27d0cfa1029940f604b9022a0773e5427050398a4615ba81bc76f0f9140d604b81ef2047171c79650178ba23cb27f9c53d1ff13f56292853b0add1d3e3a787d49f77137c7d4c6cb1f3f20744074341864e0d027c8c78510193e3621b80f49efb1d2c4064f4b832e3e6a022c045008e05fa7a3c1610df13d0628d901e89f7206c27d4efb8d4e127277cc71f09bd37a62d687468f831f0440c4ddf81be18741444cd9801e005c07c49538d921454365494f865a405a42cc4cb1e8d215e23c8f4090ab37646ef48538e4a3eea426c2ad19b1212e1568f9e90930ca4811484784b237a2420c0251fa91abe3578f9090730cb47f94835929e254a390c2691f510c7e18f87208f5715ec3d548318e7e17e224ec4cd093920be39e8f8c902f00b47a5480b805e3df2270c4cb09c10a4e191829284770c9411d4807863e3be2199c31f06651f360178efa874713441d1477d8f9a1df23e5c7cd0f951f063e687c08ee31f343b84161902e05823bcc8170ef11fae40b87ea8f87205c403476f902e1dba3d4c7c30f511e4e3e187928ecb1f0c3b2475b8f861d6a3fac80b0fe91d8e40587628ffb202c3fe40439062010a416c831105d1fa641887e890032104400481d909a212a3dec84d0f791e1642a87848e9721543a547ff90aa1ffa3f3c8550fcd1eee42a87ba8f6321543d8481b905a20d23dcc82d0f711fce41c87f28f4b20e43d2476190721d82401c84910051fc642487f08f4721243d14783908e1e0a3a2c8470e891fe642387f88df3216437c478790ae1be23c2c8530df113ee40e84fa8f07206c27d41618f0a05823c0c78302c11df63c381608ea71e040b0474b8efa0582021c753008500363a5800c8e8b1d1400642cf86420b3a168c32105a10b4e19082d28937133424d4451899e1142229c4cf08a50e9626883a489bf132c26f44dd89961372766c1931d990d060cf83409fdf0ca47f74fa38a8e3e8a819c19b1f6d3e9e30e8fa69edb14647b64f178a4a3c5a1dbc4d9076d0ec626c83b0875f13641d743b589b20ed2176c32905d90b9e19482e685cb0ca4172446d89ae11b2235c4d708d511a626b846885470cac1514f0b86523c2a232c4d708c9119e26b8466867b0c9c19e433b864e0cea786c5c51e1912ae26a84aa861f065c1874f4989ae3d227b5c32b1ed540c62918638a05f030c02681bea05b0474815c8110edb21043b64243837607042a082428eff1dfc0b05029805e0d2a813c5050c711e5642087948f6b21043da50258b8e17d2811c1ef05c940860978158a03f189c1a587d7106d40760cb833ea037013480a81bea033151429e869aa02f1c5c120817e86db01542a3836ca02b027c04d801a9d9b132c39684de9bd3096c12e88b69bb337a4206841b082e)) (q (ReplayFast.packedGroup 6 0x2bcc03a8b148ea30cac1968fe703be07140f08b0916662fac3a8911296670cac1968fe703be2fa22b9c32b065a3f9c0f08b1b164607142b981a8964700b48408af88ae715cc58d832b065a14f40e1800f1fce077c0f087910fae2ce45848af9166600b41a48b0d170a04545914c158c22100a5c2c52308720d4a582c0c90196329c5824b3996361e443ac8beb06560cb47f39081038a460c5c280ad16712fae195832d1fce42040e281df230630522b9cb1b06560cb47f381c50ae642040d48b1b0ae61e443eb8fa50eb20cac1968fe7210207140ef9183182a2fac2b98b1b02222e025f5c62106560cb429e81c3001e3f9c0ef87130e061c3c292835308660e541cd869d0bf215a22b9cb1b06560cb429e81c3001e3f9c0e281e115f200b40d487910fae3d4c58685250ae62f3e219835296370cac1968fe7038a07845f58bcf0a3a2c6c60d8b0d237e453a60dcbcf00462c6c5f5851d06560cb429e81c300763f9c0e281a90f221d643eb805b1f4a02b45a74b1b97d62f3c28e832b065a14f40e1803b001e3f9c0e281df1e2e15cc011839503521e443ac805b1636045c05a8c8c963702d460d457386560cb47f381e11646077c584866b0e061c3c310869d23060e54389817b0e0605a41da80c31e6e15cc58d4bcf97d60cac196853d038600ec0078fe7038a077c0f08aff175632cc5d88f17022e2f3a659caff0a3646fc615c3490fb21d6c8dc805a97d70cac1968fe703c2077c29e81c3001e2fac78b80171856470c59981171965470e00b800f237930ae61591bd888a03da5f5d1bd06560cb429e81c3002e003c7f381c503c22ec4586802317d6068c3c88763161a03c409f91c3169d47161988984a38702b48dd8084a37b46f428f832b065a3f9c0f091bf038a453a8dec32b065a3f9c0f091bf0a7a070c00b803b001e071457f91b900b61d6c3ec91bd068d47065d1918f177946fe018802515fd46f620480f6944b289452e4beb8412082c8bf8beaa2cf1a2c2b44ca786520cac8b3828b0c26329a8ddc07300ea30de5f5918f186d46e60568b3ca36f00941a5874d00b546d611b822f0b06081a8d9cf73034d2fa6104820b22fe2fa28d8c65f14012ce60888b38970b016c01e81111709305660a8b49233f00f48cf517f86520cac196820122fe07fa8d7d1af0a2614445d851af9896147c5ea51ad923e094c49351ab8092070a8d4c7490aa1469e194832b01a60a2a79fcf3f0239449e893893ca34b0cac1938a0105822eaa8cbc031232e06a289cd139142d468e34d91a18cd228d28cfc0ad00b546762838638a337003c00b80f6a33307748924c25838a0cac19381cb057e30928cbc78b0e9245028cac32906560cb414282830a0a005c0e1519380e6020a588d18306560cb429785350386012458851918a06070a8c7c329065a46362c6807f040d3d860118f60a31715ec1bc5081804600845ba47b7a1021eda8c4c48115b54616287918491b7144c8438f6091a711e424088d291af235c23b88daa30f13440488160a30b180c8b8518386560cb48c0c54700aa070a8bfc503002a070a8bec7890f221e3479387631eee0de404183bf0b2945ee29a8358a2f317642ca517780960daa8bac4e5091d45ce3eb834aa2e3199c20d8626a2df1edc3b7811ca2db1e443b18086a2d7184431b51698e3621328b3c3290656037c30e828aa2cb139424b5163806e3c5a8b0c7610105457e194832d20e5457630180c9055609e406288331f91456e1ee80c0a2b3288c12989d2a2af14347ae51558c260a1250ac2f11429454e00c80f683db0b2c2bc81ec8ec31d843c651518a4a0d4a8a7cf73035118f6291863ca29b1b9431d514b8c221b9431f514991fe23f4179890ca28f199c51a51458bc222a28a1c78b0e921e347bb8513043e176c2ca84f50aa1450629a8fdc9fe311547f8513f88aa44f629d836aa277182c06683eea273271c12a8a32a26f035407b513593e60a9c50b51338356189c898c81b0f1d44be222912d806e0d4a895c52b201544a6292900aa24f0aac1538940a24b0cac1969123809206ea87cc47921f1448619086a90f09447e50b82f3140d44763d887c4a237446c88e8a97077e230a88ec3c1077622f288dc8c515320ef455d5119920228dc17a8a06a22f00c41a2905f034d4456282836907fa11b285bc7370ace17d230bc61b0c2d1b2e35486caa02b006c80a90b6a22700b40d151119e5a07cc0d88508a21f06741ef873d1e6d44360b38f18a21705b425551098dfa1c2c2fa47e98322023c3f484e2a20f1ce434e51058126025400d42d1824a1aa41684fe5860e3f92881c30b067d44063248103052543fe0cd90fd857a43d283bc2fd03d241da87dc2fd05ea266287cc1010c86114287bc51f069543d639d8f9a9a17342c0eb81c91c39342e68581cb19d519be32282ad0cdd43ce23c884c9f4306240938fa109bd437e15690dea1e30f441b450ef855a03fc3228292a1db089410f8d4ca1d7089410f8d3e9ae735cc10e8e1e9b37397410e8d9a9faf3f5c5564f0788ee259a6cbcf07043e08746cb50e9821a11b2834c18f20d1439e3538fa8a1cb063c08f50e388ee120455850e18c8619c286fc0ff21a5437606e80d902fd436e01a8066a1b311f455350d78e52048286ac011002a019a869c725031e120483450d183be15ba861c32b056e) (ReplayFast.packedGroup 6 0x312a78ec409081632745b04c95992a2da2625cc4b10421f5c62d834a9e2f2cec5b48c7d16c6106478b865f005e14441a587d10e9232546254f17946a2d8c669c4d309ae32fe2408cb988f2292a659c65f0921327626b84d5193931f663e8b68994f18447fb4c9d81aa10025a3cb611f4e2d1a63ecc7d192b072c5a04c9182ae131a646c28d04f131f662d851106921f443a48c4b09a6135c637c65f092931a63e887490fb21d6c29a803d0aa6098c02d4c5b80622d02628c04b06cd312e26b84d9228230fe1b68b58986f14440e59116985715dc591c5171645182630486a904f5214e265862310a640143384c258e6e1a8260dc51107c217541a28c07a14e154a46bc2951e020a1a469c8d311ad2fce287917097db1ff423c83ee97d714f45ce4be98166020a5f0c22b102d2f6e03a857722f91e061138bda8087010c3c04bdb828a1d9c0d54bd58406140c0df4bc5a10a069a5dec07501052ede24b8bb10e6e1c5a098c13109552ec624b864f091d2eae16a8288974f01d478e4ba38a6a00f41ae4b9d852a07025c8c65b21d12e16014802319a52e067b981aa96fb127c7ff4b6b85ea18a23e5c3330f9619c25b2c51d0c0606a413c8b5f818a1e225adc68f1f892d5628f803103552ce628f803116712d3e3ec879303552d268c386f89687149c31f4b39a13606aa422c52722951f2e3e58844965b3d7c7ae4b2789fe141c31b4b0da2e61eba41bcb0d106d2c8e1a58b119ef21652586c7d71ea51f7e33486268ee31dc408f47518456069a1dfc535007a154c02d83bf06b91c0e0d2857b9ede16522b9c7df0af61d442b9851323061c0c58881a7161a1e347bb8b230af215dc5f6918f18b52c462b981cb0ea12c362b985350e061f7c2bd87510a26069c3c587491ee92bfe2ec85528e072bfc8c18c6f0fbe1c0c2bd87510ae6144c0e581a70f161d24582839519292c1629a8af295ff0e6c381c751160a15ec3a885730a2606ac2bd87510ae6144c3c887d706921e347bb87910ec62d3c8dd808301661c0c1cc8c3e95e717842a9457b8af61f7e58287508af71d4401180290ae6144c579857b0fbe1e4c0d281cf161915ee3a8802900622d3c2b9875100462c44014800123060e5c1c88b5516be15ec5ad4af38ae61d442898af3224a071457f81a495e71d44011802915e52c36579919916912bfe3a880290ae61e347bb8b2d16d51c0e3a885730a2631447ae85790aee30da2bdc3a106b915ce5868573164e32e457f87510a3215ec89281c5034a1e347bb85970d7e0cac1968049038614bc3c487830a0a13f48cc87030e1e465460386030c1632fc64e86390c7e108c3504b27964e1d442b9802916c92c9e586857b224a07142b9875103462d942b98b3917e601cc3a88029161a2c9a59ccb0d06560cb42bd80490386140c2b99125038a1d44194820700da2d9401481a3164f1e443b1808301660e646484b0d8ae61d44104820b170115ee2b98b2716ca2ce465c857b09e62c322bdc57316ca2e1459c8cb90ea22c9c0118b7d0aea2e445f9857b18fa0e4462581ab20be2d0a5c8cb850ea2008c194832d040e01b40e480ad22c2069a5c2c7510ae608241098b81a2fe2fca586c573230631a401e84f1235e0e5c1c88c9118fa0e8403a8b0d06b92df62b98b3919722d943a88b2700462df40d381cd18492df62b9918318d21e243c88f270fae2d0c62583970722324463e83a116eb01d41bc4b438ea2008c1a44b398ae62d943a88b27004614641158b3918fa01d45a187910ec61f5c7328c91072a0d246254b439eda1d4259cc5730ea22d941158519164e008c8c78bf316722cf60e481a6967301cc3c88763162b02b40414aff8af215dc5f9918f18f91d462b98bd5162a1d442bc857723811d4657f832b065a01240e185050ea22cf40138b75234e2e9c0158bb109fa2c5402b8b110a1a2c8c41187830c06402c2228be095ff1d4457f801f16792cb659185790aee2cb23eec3a11e521f747904b158ea22f6c8c18bb70ae62f54389817b0e0605a459e802b162a2ec2599c24904be2762596cb43231e2d6a591c50d0bb616541048211044a45fc5a14b1b8bb608942ca4b098a6a154a3a8c7510ae61c4c381832d064e2f5459e8bdb0a1a2c245d18579043208cc2fa85db130226842ca8253163620a2584c57317aa176c58481c50ae62f548c18bb722fe08248c78bbd0aee143429a855320ce16523aec75d1e4e0de258dc76323251d463a8857323061c4c0bd870302d22f545db8bb1167a2c561cb8391076a2f145de83a1119717ec06085e10166232a584c7510ae6460c194832b065a06ec0de803b002a140c1038bd5176e2e8c5d88b3d00e62c241cb8391178a2ef41d0857b16292c262b9912515fe2f54389817b0e0605a48dc80bb0bea2c2258acf1f161b1f741bc4b09865a0c9c0eb8fda8ea30d0c2b991830ea244940e291af17aa2edc1a487d10e92450432f91a495f3095c13589d68ea30d0c2b99183235e2f545db8aff007a075c615457386560cb47f381e103be2c6c2b98aff175604445ba457396360cac196853d0386003c7f381c503be078459185730a3e147458281a30ea22e0457c8b7d173a2e1408b8b90960b08248bf821d04162d0a3a8cb1b06560cb47f385730a3a1d4428c851f03c22c8c29e81c3002e00ec3c48111160a2c3459687450722))) (q (q (ReplayFast.packedGroup 6 0x1bac26384370d322c440be84d302d613641cc80c1119a2f22564c8cb073626cc5da80bd0a1e32f45e68bc1082201d41cc834b15922f22596c7010e222c461cc85fa9367232c1f28bdf165a02f458d8b1113663222596c22117ca426c5d74b1196222c6e1cd8bb4962301d405e851113660e6464c8349159302cc85649b38a222c6c66145978a2202b485743e5919602f438887010b2217d42cb83e5081211042218c8918b2176c1128c2a87cb32f45e089b30bb60f924d9c5770a1a134c26c82251eba20a43b18bbd014e02cc1f08c8a87cb164426b84d517ca089484d8237136226cc1f289b48b2f232c5648225178202f42868cbd0b2e2c442c88cbd072a42aa588c577017a14341a48b2c8b2f15dc03a84d309aa1f643e987650b2d2b2605e88cb0812110421b8ac9044a2c42564c50d09ea15dc61d8c7b0bb63f2c3338ac90fa12c464658441081202f428691b91876176c5888fcaa373232c2208409017a32f48dc850d165b310c6278601165946e62ed8c2aa35f1e243c887d70696310c62c8c4f0c021e0a8c7c50d19322e047c383a12227208c7938ba6a15702f428687110e022f242f98f87222642ac4118f27174e0e848a58bbaa0e3134c26a87910f1a1d8c2cbcf77010e165c57fc13f0d7e131a46ac443017a32f463c87910fae235458c803315fe41c461d4aff9f96102c46ccf7518f523563c587490f221f5c3f6850d03a22bfc63b83951f4a30ea468c8d111b20f9446a511380ea14347c390911cc942ae28684d309ae2c645908b1d00ea15dc2ec8f87104620a47938763174e0dec5de83bd15ae0f945704f1b8a263c6a853c513034d426e0ab84d309aa110c7ed4f738cbe199c5738bd29edf160c1024cc389a613543728443098e04fc0438075178132f62158c9c971714d45c4c36d17752c6e855834891972e2c5c48b1b171a0e845c680bd0e2205f4380816b09b2232a58dccbd170600ac05e851106921f4c7bb8399173615dc58d4cbd872a32f2412c823104a1f6c3a4835f08ea153a65ec0bd0e221c0426c8b8d07420e6c5cd85f30bb22a62656c4d909ae0db25c4c4d909ae2e22650c4d709b214d45c4c36d1711324e26b84d5192310848c74c8180260d4a636c4d309ae2af423b8ab098b710ec7ba47ed89ae136429a836d18bd0e8e3f683a2989f135c26c853518670db461a4c1b807a14d428884d309b2306c05391b6984f135c26c836d18cd2f660198b9783ba3ca25c0c4d709b20db463a4b6989a6135c24a4b2b9eea3122566c5830b6d2b263a4854e900b184c312c0d3051102f605e8c4f16d200ac3128409068e1f643c9880516aa2f62562c6131755201684d8b68817b189421f80bc8c4b02f43128c4f0a56444c05e8625189e14ac4028cad0226402c59548058c4a313c05e84d309ae44ac2488b2b0d1e0444613462597b2147c01880bd0c4a316c5cb8b6918662e02312c4d309ae123c54f8aa308ee32b205ec625189e201405e88cf195a1c343808699158a0e3c6404ac5a29631b45628ca108962b241d0839519252b2626b84d919a62b32562c4d709b2109c1ca8c9307422b2423c8ac4919f134c26b8433091d02f605e86251edd02f66488b2b16d21894627880502fa05ac64980bd015e233c2198441195a044c5cb48cf8e221c0426988cf07760e6c2f988d099231894627839516562da40be816b09b2324c05e80af1179201666184d309ae10244028b9708363242402c4091986134c26b90a7194210346484625998618942048f728c4b18940188bd88c4b330c28d834b0faa206c31286010c4e330c3128cbd100932fe8028674997b134c26b865f0c02146c1a587cf0ff2032c1f784791979201626984d7172e201432f8ae7197e32b2604c03f0e89201666186250c023d02312c6251986146c1a587d510361f3c06287d909ae13546508fa71812180c24d8b97234e32b4304ccd30c4d126e301876b0a36202c06486290c4e049c3048279093620148d2c7b521dd1896661851b069618948d28ca0a34f109464e518989a6135c26a9188a34b330c26b84d51f4e302430187d510361f643b5851b09a6469435f91a7083e32b4313918988f246228d3c4d709aa3e9c60484d3193a131c5cb813f1015469666184d709aa3e9c6048ad58c0618a2312ccc30a360d2c3ea881b0f9e1fe430083eb07e2032c5cb8ad5234a189432f8479234d2b5666187010e1a0a9434d8ad508ee469e6568ae7886e3fea56ac4d309aa2b5457384370cd632b28d2c4d309aa293c080818f08ee1c7c81684dea33331bc313519580963eb27b9c41d08223dcc5cb518f88023fdc8c1c0130a020d4a8bec42d194d45ce3478ffaa297135c26c8c50a22744b45cb50e98d363fea853c42f1939426e10e8bd8a103135426c906780fe16341c34fdb8dd2131a7e2c61305113dd626984d7091d3dce64e8ca09edf0e546274f218982131407a4f1789ae13547d34cbd892a32b264ac69b092932462478cac9867134c26a822b044e32f461986e5192131f62d485f49007200c3e84c6987ba17ea62dc41d0826330c6538ca09897135c26c8b690a2231f45b18f17192a3c746258c5b06961f643c98b41034e3c846348f5f80663ca602480669e432da43368b4b03ba1f643c98b41034e2da426b84d918d32bdc1b68c6916b1312e63e8b631e2e3c7464a8b690a22) (ReplayFast.packedGroup 6 0x50e8a5804318c2134c26c83e12296010c63087110e0215241cc85f48087452c0a18c311776010c5fb41438a92050c1f4909b16350fa68a58bbb051f00b40d58aee8087452c0a180430a0a152428983e9051e00b43c08409194e41c4209840f186a309c3fe8f72851f135c26a80c70196101c838414397020a3c8a58142851f135c26a86010c0641c47d38530828715248578b810e021c342a481432346312a0a1cbbb170200b428781cb03521e3c40d9171184e14cc5b48c350cbe10743134043a32a2eec5fb9195028630d40218531088a312c0e785131e2e41c42a483e9005206a43c7881b022a309c7b98f5d1702102433487ec8287010c29884451896073c5cd408b882a189a021d1950092015c1b6871102fa05e4264870d04ee1e1c62582a30382070c0e28bbb1e5a144c8408c5f17162e045cb80c9005a06a43c48791018a1d8c5d790710c1609e413d828f17ee087403a8745010e020c09281430116010a5d7cca7084604546134b978a9242ba5c5cc4b0e021c342a4862123451e1e8ca8be917761e1c0ee804909ae1354289802d039606a43c480c5175e17fc3059071080e004c0334aef8a26072c588908503511e1e2a48bd91635152e00b82868a63135c26c90aa835714d42a48c950356309c2a58c4f0a66330c2988c5b163514ce01a8b968a6314d45778b810356309c2a58c4f06da14cc29884f109ee135c26484d500422e2c7b287890f1e1fe440d8665192241c2332c0cb082a0fbc1f886270c52040433286a70f0d2bbe2a58c4f0a6a06ac6138c950ffb10e48b9454b8a6a1ff42a58409083a104c5c08ca720e1152e64a85350356309c2a58b810d1e2bba5d7c28d052a2ff4589c0c904f12bbe29a81ab16d2309a2a5c7fd005e152c5c5436d89ae13641b68aee8a9713c427b854a8ffb14d40d58c27192a13c427b854916362e2c8d38baf006241c45c084110a97407c1a5854b20c11eb689881a8835714d40d58b8108de3272222c1dd00922e720d5d0db192a14d427884f70a5e135c26a81ab20e23e9c2188ca7085a18446508c4f080e00bc063801706963eb43e7811316262ff40628c8c8357436c64a853509e213dc29784d309ae15248748b8b03562c6c2228769948a11dc52041ab99a628d426980cb005a044c661914b17d20a3414a82b917fa09e489587af0f5a1da43fe878f01d60fbc0d5813f08ee08245228631063932366468be8a25700b40898cc3229630c43c08bf6a1d3436c27884f7189e43a42218ca1019600bc1a587cf0ff20fbc23b84d3146143a651590db8a6a43a486d8b80a1d314d42a4840d083641c465e8b1aa1b7102429a8549194e41c420790ae992b14d42a48c95215f0f945fb50ab86da2ff264acc950a6a309c08a8c4aa0e3135c26c836d18c93dce21c8f5d8e021c3489590e8992b32546508f5d005a2e2a7aecb8b0a6a312c0e784f103521e443eb84f10e02134c26b870d0a921254247869b081210e41a58c4e9987135c26c836d1625325626984d7192a10f42474c958a921c0426984d70e1a325264ec6210a6a1c0438685490d32451c6134c8589ae13641b24c4b89ae13641b68c16987f07447b04bf789ae136461f4be983ba3fe25c5c4d709b22e2a465c3e511952ebe3478bae97932c6c29383e5179244bc5a94bc987ca312a5d7c43d1ff52e6e2898b7b8062453a218c43119392cb602490da96370f9459d4285852a0a12588c51303962bca564c031069123660ab80f49197312c1cd8b5287cb0f9484083e911960e4456488d917492b260158bb491b30e345e48391017a2ed485c87d90eca02cc107919291ab10a465348cb91960fa41f280bd21022e942bc82190a1a0e3c5da802b06921f4c7bb838b22f22f22468c65f1ff5232e1f48bde904b029c88d40f9803203e23f6c6010c4d1f763ec876523251546115821317ed0fa601480bd0a260f9426a84d9043a1f843c887630fae0fa42c0838d07220e1c1a4806d17d231021f4c0bd0fc21e347bb821d0a260f9484083e916f62e6c2bc8f5c87d31c4438085f5017a1f843c887d7039600a42898cbd07d210242208443086e0d2c62c8c551892199c8a143e9871e1f843c887d70052144c1c5834907d2310a1f2c0bd11960f9428980290fba08743f087910ec61f5c2a88c8500ea020c0598c97072a0d2462a4551817a144c014821d0fc223443c587490396176c41287ed11aa32242a8866711b123463c887d7081211041a58c3b18aa20962bb8075197a41c42048441088646ba3eec825073600a405e8513197a1f843c887d7165a0d243ee8c42904b02f42048443086e0e6c0148513104a0d2c3ec87930fc1233606980f08fc300a4289821d0fc120960148513189e3164624821d0396199c1f3d087034d0f9646583e500562c6c1f347dd87320fa60be816b188203042f088cc87cf02f438887010bea26cc00f802b197a2f7c1f38c7918862c848a5839518ca1f7464543e782fa05ac1f38441104a0e5406088d1191d0f9e286802b0006135c61d8c4f0aee176c1128f5d10463c9c3c1837b0c020fa41f38c5908862b4a412c50d003e000426984d717822c0c2bb85db044a452c7ae8bbb0a6a112c4128ae091a31764466c0b309ae135446843e587ca23345ef49b3886e3dd2466c9b30c42232c05e87110e02134c38684d515923dcc1108baf02ae)) (q (ReplayFast.packedGroup 6 0x26fc4cc8f5d05e640744d04f89847e06fc00a82029f0f1c1c17382e9047e3dce03e82029ee308fc1004f65867e40747ae8269033621fe42e887f05ea222a7b0ce531c52176c111898e9ebb23cc87d89be8517140427e8295173a005c14545978056165a3bbc5110eed1c0e28c870295a33f6488847df8e0e2b42055c18f0155143e28787de9e4714647c44f1b80560d2223dc71b08f5366e28f91168fd30ef43f44acf80a22b3a6c8d0ed1b351b2638f86c899af0f748254cd3a24a3ff25cbc537172d234623f88d08ea300a43a84cb3805a06a2653c51120513286015834a993b14347c34217864a461a0f6c21703d9325624090d890971c944254ac98a3e2b22618c21918612116214884497ef07845fb4c918e7e3e6a646c0231e352e160188b8485a30bd41684c81884a3fc2636c18920f920be193882e900f1cb44034c5b82c605bc0604c4f816602d46654c4b8a223e92619cd0b038e075467a4c3180e63c8a613c51b0695306e01980f697f3196c7cf4bf78a461a2c8044bc98a6e14e438b47458e8a1e240d14853832e440a23dc47b10a50a463228290975f1c2c383861f200d2e6e00b810722292e5e2be85210a112e2e0f18068971314fc1b44b81809e05fa554cabf08fa2aa2595cb2b016a02cc66b4b2b9a4202b46c84aeb832a02540bf498990fa26241de898c95c7185c1444ac789b202640bf4aad8a8e1ab2303c4750c0d297e47f80e91435234623e847315c521061868fb48fff172428447fd8e0e3c623f6c72f0d311e060ce83df01811da61e88767813219960cd80c08c0f1c948704431991242045fc44018c0609e21dfc0430a9214c41df840116c60f9407387110e0213642a4843f071e0e6c1ca8c7b196217cc2188c8e88030efc8be80430e221c0426c854908022d841f2843f071e0e6c1ca80e718f232942f98c8b08630e842ec8ac688030efc295912f0a92010c1df844b09ae2c6c073843f153d0efe2988549077e0f945b18549077e2c6c2188531179219942a483e508022c6a222c44b22751006288804309a6135c669840117b2111441087d70c0e00c41a5847d08e62ab2303cb03179a102c42044458a2206ac8a0854f0bb61112200c70d0a921c043508b6318da19b45a543bf877e012433280e70a62010c288802f06961f443a484d709aa100430884070026181c6698067038a4502303c511005e0d2c3ec87930ecd100633280e70a621444017834b0fa21d2420086070356154c0e58bd28c0f1004303476797a61f845b146078a6217842ed8c8f073232c2200c66501ce010c288802f06961f443a4876708f2112c20091408c0b134c26b8768877f2354021866501ce1444017834b0fa21d243ec875b0f9e1fe43ed84d309ae0efc0898b210896032c3028aac877f1f6c01780e70a2214c40218b2503ae306c1df8c8e8c0b063c0d584c90902044c23b854f16422bac1ac83ef0b760eec39486050c0e1e1485f46658a623124332878102262c3a3c0c6650a62135c26a87811886184420380130092312408a8c130f0f07740334781808614c4624844b0ecf135c51646658a623124021854916362f242188c430896110c62a8c490e221c0426984d70a9217d42ed8ae108fa2b4a31cc6130c7119860168767035114ce10a8b448a6310d47ba444597be0744598443b8ffe20ea200c1cb17990fa63928fa086e714ac01a843f06a50db60f78fe481cf10241b98ca706da00b428980e70832104c64d9173183e073c8a740e788120dcc653836d005a144c07384d309ae310c2078c4922e6304c0e781a919661e2c3a48513035615521b9c36d005a039c20480430356135c26a84d907d2316420a8c431f4e10047fb8bfb018e006428285ff0a0e0e1c61d8373161e10ec5f4828d03962d9221dcc590e021c342a4869b2342304a1f4c36d005a144c073840901c6010c26984d709aa107420c8a5f196e3e9c2008ff7181e031c00b85050bfe0fa413c828d03820714659919686e7144c01e8f650f121f6c3a2878306e62e8a1f4cf710f5d0db6073836d176a10745f2436d86da10246538bcc86db039c2048413081e2caa073c40901ce14042958ff706da2f9420a8bcc86db010c07384090a023fdc2958529071e0e541b6841507d1039e204900b01cd0fa66448b73198e08ac8c7436d8a262d8463c8c8b194a0e848898f8881cf102402184d709aa0db420480e71642103c7ba8b2481cf038c6648409071e039c5e6840f1eea2f4a073c03d03a2144c20481ab0226039c0d487890f161d143a485550cbe3fec63d807516c50db664084008087010c26b84d91711010e0218cc30a92144c0e8844520e214c45c0836d215e1804011841503521e3c089881b184e2344313436d8086330c01185131eca102422290710a622e04300804319860744289836d035613242a487890f221e3c3c587f90fae206c3a488410aa615541f485d70cce1984613843b0cca2c6a298cb970086330c0888c4b0a621a3c5b44531808614c466144458086330c2a484451702329c2188423163614c60898c26888b135c26a8fa70a622e5c2228409083a10047fb918307d111160218cc303a23d843c7881b230a309c301851309a6135c8cc43e989ae1364619414386ce003c1a94043a2962eec0218c610a92050c0538bf7043a1f843c8876307ca009c5de838b18bd) (ReplayFast.packedGroup 6 0x9144f150718496097449c501f9f0638167c8901e933340744cc8986955f2abc55d4999933228ca557c477155d26664da84ff09fa38144cc506182760bb271dce3b12ba091c49d502980aa06fa80fc96b04b229f27c8c25d04c2255a560cf91158140767e989869fe3395c2ed8e589c0b08fc6c885db1a9f38141078d4e9fdb098c4384fd39f3e28ca108c225042234f26f3cf9f1bcd2646393818d1321392e7258f9f84c622727cac26304c222ca7c8c48114a93e26322847a9f0f3e1c43a824511253e1e124825b12753d96029845d06d5397672e88c49ec30b5c1444f4789022b02766ca23048e274a72ec24913a52cce59988b7048e224a725c8c504be29f271dc259048a27626f3c8c504b625aa3e1c7c3108e21d26f2c5db1d9132e66f38de495b332e456c4e319dce176c7744df38982125a6f3c5e10bba37ca6f2cde70bb6379270ec1950d7d38360598d4a936f12044db4da98c8a03fc7a34cf59e6605fa627cc4f197f35240568cf098971c940c7848109c5247e48f825104d221ea48fc86704ae247a4dacc4b0bba26d2625ce5d0bc2394a4dfc1930f3526d62ed8e50936324a44d1c26911052646877911d066525f63ed835e91e7008467748eb85b60812445c2b113091afe35f888982ea02ea43fc0990ba521767668f95100d1e6e3969083100d1b067f6805a8d57066c7cd454b807a1d32145c6ab1f2109064be825710f9088e1e880c28243048412b8255110104864bf826b10f502163cc82410516263c37f8085067a1c1c09082230a461bb42a589ae8c6b32fc271454b8a461b148e28e20844704840428e1d0662177472886ff067a13fc28584fd072a38ec6a682230472095c2e983d11101088e4bf823f1c0630c42a5879a82431bfc04287071c5e148c37689910a4a388c2918e330dfe0cf40908565130a1774714825504d61b046a0802b07160f6c7138bbd0eca1f647e58409082e125c71641218dfe0cf44c14085810a148c71782230242263a0f6c14511d90486090808503ba07b224ec763177907b629585231c7635340158e2f0446140427f8cf5015a312c1428f711c1a380c8c98fd303d9048604281210a4638bc11186ff093a18bc31a82c71f6a407407a8d4d1b520514471826910b91afe27f84fd0e260b2c05d8ac7012e174a090c6bf03ba148c71785dd1ca2088c2958e3b0a1633d4012838b1a9a392c05681208d7f148c71786bf04461bfc444833f203a058c0cd8d4d10fe01a467a487f9c5e1c1c43f48898a461774728852b1c76142c475838b1a9a42c47254121977a1d943ec8f1a810b1c1c37f86ed0242222436280848113191433a408584461c1c37f86ed135d000e04480030109222644481df1cbd2226111898f04461c1c37f849d0d8a222419f901d02c6066c0348d5119f221fe056887f0b2e0baa444c2231305048638386ff0dda38bc719879902411d36012874c910b012c7f447c384be096c4ae412183be0482360c88910f6188c2e8888509720f82090c6ff024226fc24ec9331116099c7d989a28243149415286ff0d861b04718892f0242268419f819b110e01640348cec8243099412688871302025c09083b907b626dc40381932075048605f839d0182015c1b78181032a067419988f3136e1f2409087c31362127425789b49c631bfc4c1833f033635040348f6519d9260e7b08984924b23ac440826710cd23ae134826b124d1d3602d874d1f49222e499826911150a2e12086ff1c6223ac145833d1c3e0cc450b48eb8a463972145c799131e090471887070dfe1bb41458e5d03c633dc7c3898504aa09ac4758925132123ae27f84fd0ba621ec4c1809905f602ec0ca88ea9f0f1bfc19f819b1a9e3d96056887c924b249443e428b8f321c1c37f86ed131e0a2c7b0c26712410a2e1458e309ebb204c41685e285171c1c37f85971c0a267419f816305d63d94145424184821e647cf4e4d94460ac451a4e4584a62602120c7990dfe090419e8e31238a387a707c23f0ba5312e28084ff09fa1c1c7c38295050e005c09981c3047e0baa492cf83012e261405d82fb032a23b2165c16302de02ea145c28b124a0b2c7074c07820241a2120c2410f322e725d1c04b06d12e762f0898e84833d843cc8240932f17445c4424184823e7c4cb49bd8056266e6038348932f0e2c1ca8e4d132e38f24ccc3d10ba50e9e1d38b88932f13fc27e81dd19ee312c3e78f250fb6265c2e9839f074e2e8c7224997847208fc3d58e04848309043ccc799044608846a747999a820894718459789fe13f47c4454b8fae3c6a120c2a50e0e1bfc3cc82410dda1304317852b0716131425e854b03ae165c2ed89b1137a23cc4db87250241165e27f84fd19ee01248268b9d047e3e1c7078e05059626642a6899a8a9724bc2ed8d4f203e38f47268cf700ea165a120c50109fe13f437f824103ae265c2ed854b1eb9265e27f84fd0dfe33dc024904d173a08fc7c38e0f1c0a3d747b282cb04ce265a120c4ff09fa24bc2ed8d4f203e33dc056886707a2174c1208f83017606547f8501f89fe13f4024904d173a08fc7c38e0f1c0a0b2c492500b832a02ea3ccc4fd1c6235042ed892f03ae33b48268239047e37e42bc8c310f32455a7fec0c908013fc649988e305f6249a2a5cf87052a152c5ce4fe584ce26727d6c26513413e7e2ed898e9ebb)))) (q (q (q (ReplayFast.packedGroup 6 0x261a2f1ca350bc6171c5194e4581fe39122f1c987203a178c1308f9123d629727c8c987203a06b47c8501da3da1bfc80e86ab03ba3e0a8f6d01d2066407437f86ab058647b404282a503360cfc4c3825d012e171c2e587130e0e1c4438583b91f06015c79490d30022004c07e810102fe08fc14a82110b6e1b9c181861f12ce0fec187813ca3db02147ec501d8b8e4072875c21d1ad135ce8758d72a3d71ca43db51e99a160574806c0e92019479e3168508a3cb1b9c31f51e38a6e15b207dc0fb0111478620a8e92a3bf0fec30f51dd8a0a141c2e94779821a124a08ec0e9031a0bec18f87c70f921db43bc811ca3b7469c80351d98f6243ba79fc0ff0c8a3cfa8ebc5c30b82021428451d582ca11a27b9c48110b904261518109037d0b9e13f82e71ee60ba28e9c3f520522e428e8c1750181473e1ee80bea35b0f8c8d651cd84fe401a8e5c3f508d147260b1833ea38f0da45c851c5832a02648e1c3d10181470624089a8a00b15f42db4673a00a19ca0a5c18309be2044407876d0eea04760a5811ca37f14dc2b547bf85a20bd409287bea37712fc07a51b9856e1aaa3ffc5cd0ffd469e24291a6a3671c6c3118670a35f067c87e4103907e040c31090e0a35b188430f51a787ea468e234846502160da28ccc61d0a11269e23b89a688a30aa404441038c92040c383870b10021ed4228519784fe0ba2816c11f03ae19d2685c47d031e03a4816900295373a840e58e1a8ddf072472b46779e2a11aa228c45115360f8c13b861e8ce719dc3778672986730cc0e98d0aa32b46541239186a32b27148c7c2491135461e448825f13ad4506235914108c9428603d82029e0f0f742fb4f059e0e3f5a4d0c4ab02da11b2447c88f043e3c124cac101206d223e38d89a10ced02164ca8085230d1b2e85086ca810b261c1228085111e250a8c3c0850b8e271a817d02f04b209144eb502f9272091c4ab488f8ac6223a4cac99507ba02126b0d04d205d22062b188808423358410846c989ca1a6223dc18f08f6188c37986c8a30b0e54296518384be09244eb49a193421b3279fcf3f0ce1265644e8085130e171c12489c692ff120439284e2911f16942fb48818b4a0f642fb487b932a28d226ed02d09b9219e4bf886710f60964122888e90f72204126887a90cf25fc4338869048e21ba4bfd18304b60994127897ea30746b412f8249126d221e0748623110d45f68bc825b048a22328bcc86b049224d2703ceef039639524c5c90b01d2291a476c8ed01d2262a6fbc6ff0e1636b615c869a9aa7381c1078d50980f23ec07489f693631ca46034929a1a62aea43fc87f1a7e082c6a9487f843a083c6fb4085810a28ca35fc20f1a85021635f8085136209744944085810a36b40cd839910fd225637f870b057a1a6a125c24b04c6225235fc6bf1f3d265686f89948d7f1bfc6d686ab03ba1afa8b9c481146145c607f872321be43942f0876f1086022235fcf9f1b5a066c35f514f9c0a26aa8a3c2fb10b9366672d821d1b31450e04b90aaa283041c202512b833a02641ea80c0a07703fc8344d239a46075c0e58cf0852303fc1484e4584ee0a42691ce510392348a403c72d2076201a6d8c7250f6d36b68958a3288a7190c22949a1903a20f23dbc18f0f6d221e6d8820b1b591ede87784810f6d04865998121110e39144d04ad388ee2b4a898c03106951b063608b08810b0214519512f87b628c2895c987222b098450b50af9026261a2cbc2df02fd021688a8987010a165c85782bd102608fc6b050afa22a261c80e8597215e066c0ee86bea23b261c12589c6a15f42bc4095117890229fa88ac98704c2407437f86ab142d178e13083bb0bc61744539511381b605fa888c49707e61252881c13b0266101287dce5d1f3e26aa876c4890d413e7e7cf8986a1d310dc46c50db806206a286cc01700c542fe19e8f9b032e0c6a858c031236542be0d682c08b2f02142cb89869ec3036c7b04187830e0bec18f49839c0a260a855c19d07b60302841c3bb12593fb6014876123253eb601480030ec31d840d34f718d2e04624c1c983125d2ba601681a68b2f165c6b0414b82ba052a4d1c7b5052126064c089a3131e096c45449a384ba268a4c0c94b12533fb44944925883a2ce248fc7c3123e24bc443824f1301164e2c98925125e3eb44434997a05201544cb4ae595d211dc5724f479c96261a533c497092a107c23649ed94fa0a9c53340c382661902042c0c3130e021427f84fd0dfe1c2c7a38f9b02ca084411f8f7104060b5400a82a3038523764f6824911b941f651a82ad112d3d1e108823f1025353e51a82ad13fd2cce599826104c6092c44742118422353a061c0c303ba3d1a838c3db092921fe27f84fd206621fc0605037831a40da80fc4950972124a7c3c34f0a593d1e4cc89869c3b04b409b831a933328cc423c25d12851f0e7c382630496097443445938f86211c130826310dd030e4c384ff09fa40742c985d301320f44061482d938e092c51940c38186066c409cecd0bc7098412589d68b2702144c3901d133202fc80f8565054a3e0c1dc82ef0b2629f42f183db1575178e7a389be8b271524177826114fe0f6c1308a7b09021c8c13083b90b72387453d890f0312138c409882d0bc608942c983e9150212d453c4e3b9c760984125825d126d407e80f907112d6) (ReplayFast.packedGroup 6 0x2a0404889870252091c08f84bf11fd047e04885c1130e04a412381490bc6085c08f820d044223fc0ca83dd0ea6125c6ae411f8292261c0948247023e06542e085e307ba1d4c50d89870252091c10b862302c1085e240847f1509046e1d08a728123046c25c8149023606742f185c107be1d4c2e289870252091437f82e7212e23641778217129a46e42568a4903060c940748a3f14a6280c2688091024e03fc3bf4217a21e1bfc355909716b617144c38245110e085c190c4ad1485085e37f85b9042e25148dc89f6842f1a9c09384cd0e36060c19280ff0c8a1be410b8a3885cf261c0948247144e261c0948247027e057408fc31d0c76297c07a901d1ba9046e4c38129048e047c0ae811b1442261c094824702ba289c24087250306261c12384df101e20741f484af143d057617e8a26823705241ee811f130e04a41238a21130e091c50d84810e4a060c0749003201a20440ae876d0236015c05f423b82ca474208ec2b10239052611d85e305ce052451a42e7930e0b9c190411d88fe0472190d187130d08ee19089870bc608ec8c343218476261c173c247231d0b3e288874c8477052c51a41e98492231a0a5c4bd01c905260728341054a342c2f18987010a1bfc2dc81290492239472e85c5029222ac44f88970e36134432284b9114234ec8d9886110763c2c89088988293170c2e2870b08fe11e445f91db118104a62f189c681cb261c37f85b901ca091408f830f0516171411d8fb5060604a44848a3d129228440c191b903d2049417389fc8253047c11d8fb506061bfc35582a505160c3c4c380e5048a0b3c8dc89010b72171450381e909021c940c783250292049419089f30c8a052c09484b1147504a607f818f02510c864fb82e714710b3e47381490982251211dc98701ca0924453828b0b8a047c187898701ca09242f185b9031e08ec167830306422182167c30f130e0924430823b09021c940c785c5130e09242dc82cf0643227c44c889703d20494173c0ff02510b3e37f833f02c617142e083250e0e0bac7f7889f112e080c03f8f8b012203fc255885f114908ee2e2830f130e092404286ff0b721c2c17388e51f360cf40b282ef0546227c430889904ee02440f4812504761e7416742e78b821c1c18182e7200d0a2e08f898701ca342c2f190fb14aa3ed418186ff0d560a941878245064a16e439284811216252c50981492372291c4ff8645029612c4528414b89960a2c80141298122085c3cf823a823f28c408f80e51a16178c37f86070b8a04a43559097054a0bbc0a5831b146e11ec2618a2a82c3261c31d84971cde082c72d414b8bc6342c30385c502521bfc785814b09021c940c788fb0642137a0a5c6ff0336170c8dc814a8253261c12486ff0b721e8485f82a522fa0adc4558725031e132c124832510c2226444b889f0d52191407f8f8901221be44508161096604a445247a184921bfc78588608c0f1bfc4858f0b1c96021480282c98422261a08fc13f09021c944c380e5048a0c9468585e3010a1bfc164819b0d560cfc152831b02921e842e085c50c0e0b0c08f8a49147e280c04880ff10be12bc529485f824e216208fc725090204fc18d898702920bbc0c784df1022203c3b687b5103a217c1f4811f1c3a04cc32082ca823f12040c78707023e2234176411f8e261c44101809302fe02ec07e8057023d223613b8291095e27ea1f4c72507d20894865485f831e1c9424084df101a47644fb46078b860a942408725031e1c1c38582b7128a401c26f827f1022474c400883f128e181c8d690f88f431bfc2408725031e252c8dc84df13fe0c868d288108593261c68585e31cba1204392818f130e092404288ab22fa401c26f880d0f7641dc44c82c923b2225a164c6ff0e160adc13f8f9b02ca0a8a072c5e313a2039418785e311ea039468585e305920c843bac2ad13810c862f180e50642261a164c9870dfe0b2435582a50643052426089ca8593274c2e185c50b821c9404286ff0e163e4415b81b31f360cf40b283030546466444689c913860ef40478321024a471c05589cc81cb178c4e885e310be039437f819b067e0bbc35582a50eea277426188f482970f746b040e58dfe217c0cd833f0d560cbc68585e313a623e409f82ef054a029c68585e3010a0c6c16181c504e61e8406289e10592060c39284811382401c07f84df029617fc40880e504f6268a47cc6ff0d560a948dc89d1030612044c3814913961c942e18085126a137c80388110eda20fc8e989cd0c860404816485f9a16178c42f89871cba278444687250b8a27044e483bd0f6d217e37f911d11f2261c37f885f032e3e6c472c2b722f9217e4c380850dfe1c2c472885ea23b43ec09f8987010a1bfc385917d11cb0adc7cd833d02ca0c6c8e682a290bf217c12d88e491f323e448f8197056e3e6a7c8d17d130d052639281489c97161c1004d0b8bc644723bac47b13a90526240818f23d203a48018d0b0442203c0ae87750291178e7c89143130e178c2e38e4aa03b188c50d4f9f808e043a2f1ca350b8e178c5194f3f93fe242c52c8a471a771c6c79f4847843e087469d45e38bc6211c25f8a30908f178c42384bd1461211e42386ff1f3e1aac1528f910e4627cc51b89011e7e12e45154f3f830611fc07486231e7d3e462f18a30908f1bfc7cf91b9108e)) (q (ReplayFast.packedGroup 6 0xb4e37982d28f83084c7f647b783e208ca3cdc0df088d1c4e0f7812f060a0baa363cc6d0f8241d231cc2a714d116e62378d60874b149c31c431f9a1e02b46ba41278e261c442c38207122201ec0bf408d811a12fc04889ff0b5a023426281270122023437f8853142d049e572825313c22b9412989ff0b8a1f2451a8ae5024e120415886c6824f02340488305024d02364ff8091011a16ac18f8333861a08da18fc13715c90b461de8a72826f2a7c50b4103975e02ae22c810e811b24044ff8091020602ac09b8a35146e3ee417f90c30b8a271c192808d1452134438d818b0b72281c09286a91b5227ca09bc13713fe040c05590c3146a20bc15284b91691040e081813710c6243c12988f68207040c50b4127846e0242091cd6f015a3412081ca9f024602ac4ff813705a20ccc44d8127147e17042e185c5023a227c2688183063e1f1428481030e3617142e185b90e16228444c91a72242190c451410383060c7c3e3811d0e36170c2e08509107e20042e2870b1142469c45184790206373c13f8896866702ac44089fe85a304dc455412796b6226a091ca7f1486294a055ca31066627fc2e28ae5146a28dc05583bd145102ae04889ff0b8a02ac0c7897f101a1f9c39284cb0b7223d4481808d074a0d5409186ff0b721c2c15b833d1f360bfc0b288fd054644846ef86431722241a091c7250f6e23ea055c18f12fe20343f387bb09021c9437f809113fe17142ea82090e0e16e43858123054a0ab419e8f9b05fe058c0b2879b064a023440e87e9074a0dbc1aa812701560a8a093c14d13dd048e0c7897f101a1f9c3dd84810e4a1bfc04889ff0baa082438385b90e16219404787e9074a0dbc1aa8123056e0cf47cd82ff02c605943cd82a3064a02ae13b8ddf05a22e442558a0d024e02aa091c08f0e4a063c26589f310221ed440687070b720c8c32280ff052244843a58a0704ee048c17f82e890cb20443da86ff0b8a17541048707029a282417f833d067e0adc0b189f51c8a0ba21efcddf17210cce09b89ff0b8a0ccc509813713fe17141998a350902285c12983df0f930ef44ed4333914e28fc0c7889b16b61cb419987c9102a219470e88c890cb2194470857118d9387638d848109bd375612b89e09427284c5104dcf88f243e487083e30c422eba6b0c6770efd34ee74b86671d35275674a89c39dd619a4773481d829a28221efc2b107bd1e6e47a907f13851b1e0c882530f36270c17989d487bf064412983df0f3516c62d885088c6b207436344758e4a190c23a86349a17037c2024a3f946a0ac444d48b191620aa444b4a3b947e28ea64ac51f216122b664a82b1055a22b264ac8b911630a9c4584929925228d25adc8ab05f621825a4c89710c2228469d88aa95f30f045194a0f941e271a572c13711392b660cc8f36953f094c4e34a53826e231a51dc8b314762312521c25313c928fe57c9158947709544484a39895e101c2234a1384a6274208fcc95023e11fc55149e988ee27a24f3c48108f2279a443cd21110e3a52507c257146527fe09b89dd938e28cc12b889c939b28d41588a16934310dc0ac479f8e0e1c2c4d0479da10a069209bc79d026e02441ee81e103d512ce15286ab140104de3cf912b096604da4e5c4b9125324044f98a371a7628aa259c57d09651e7e51986ff0f3e1aac89c479f854a1e7402b86ff146a44e48dc8a31090245c44f941378f3a1bfc89c91b90336024437f8fb305fe08cc09b81752156066c04886ff1f660bfc119813704760ee407e86ab054a015c3cf892914691e7e04886ff1f660bfc119819b026e08ec1dc80fd0d560a94420885300ae16e451a872321a61da448489d114ae28f44fe879f142104de38987111112244480840c3826e030a4e4c72b0665268e0ee82a2922301f4444490d892e1a8a3cfc183064a0494354864509a22d223cec79f017e179c2be879c920b2b94240847915c123fe04c83b085cf0b9c51148f9807a209e011882691cb008c3ab81a28a97145c2a548c187ee11a2452ce310bc21774779488f94021a8a446c47f08f22a7a444c587040d049e0938125141d221e0888de2909f067479b480f97f21dfa3d0c16511111e7e8e78091017e08cc2c3879d87a212ca3bfd0e31fad1d4e0188c2a8d9b08cc11b8305040d181e3ac87a68bc7060c48845d391a2325456c41618c260582259c5410ba511ee552825513b90fa62c3823287bf23d417d89d485cf242c1788a1281cb1c4c38387110dfe039216bc7130e22392c8508f7a8517036c16b8282842f0f6c05f41498b0e080a094c07d02fd03967fa81c2812302444c38d0b0bc63b340728091051628d2072c4bd0122261c09482451a16252c04889870bc6204c0428091200a178c37f80e51e16392c16440e5946a1bfc0a486ab054a46e407284b90122342c79f4161a332111a0a5d05b200d02460488a34823f325455e40918122131404884c101ea261c0948247023e297c04884bd042e125c6cb8da70dd6086c6e7411f8296024608f89870252091c0488161098623fa0b0c11f0972039208fc0910292178c08f80e5097e243438d910f08de1bfc355909716b6066c2e083df0ea60bbc1528987010a1c1c18d816105ce1644366884f0f6a0fa4855816f05d90fa613b8291239a23ea173c5f70a92223a0b0c6231209047e4c38129048e) (ReplayFast.packedGroup 6 0x133c2088b710f9e1f6c1ad8bb916ae318a5b8cac91f6200ac59f4001800243241314b6d88562df2131c06109a2132c1318b771ea61f443f885dd0785098e03085dd217d0186000850b16e200c45c391b9159242fc3e787d91e4e1e4c3ed8b9f0a42328c5e7806104c62e62030c4d1099a00cc06a801b00da0ddc641807f16da2fd47ac81c500c12f3e26884cf0076012c1ad8c70973f2dc456487cf0fb61f643c984d1099e098c5ca8b9f0076012c1ad8c6a973f142c0188b87193e2b243e78f27173d098e1318816973f140426884cd006610ac06a8fff0036127c036837718fd2e1e2088bce96e32e7c5eb4001814e140426884cf09962e1c20b841d08222dc48dc83c50fde1fc43ed87d11f6200041ad8bb916ee2f2c6408bd096e3029c28584d109962dc48d98348970f029c2858b86979f0d2c3a783eb899a133c30083ea96e300c45b88b9f8a422f725c3c4d109960f1483b834496e300ac5b34b35899a133c2088601166a0d325abc0310a02142c5ab822b16aa2ce45ed8409083a31745be8b86966b1d3c1f54b13962630b459a8cc103aa2f8a59ad0b118ae2dc459a8035162630b48e68b9f0a4a2f3c08a8cb497c742c462b91cd173e1344265839b198a176428683c30fee1e4c6598be296e32c4c61691cd02222e7a589d0b118ae13442668b130fde3c9c5b8838f23b6321a606c4d1099a15dc1ba4b139626474c6604b8b80b61d6c3fb4b13a162315c2928b13166a47345cf902d0d2e044c65a4b13a162315c01a8b8b0fde1f6c8e38b131982078c0334b1397161fbc3ed91c70fea208406290b118ae00d48e68b9f22f631cc1cd8cc50bb214345898553038a019a589c4f703ba3c3c7d1828d162630328bdc4d1099e45ea5c5c4d109960f1405391d3171633028edc07506ed47368588c57239a33048ecc525006e11041a951d18bb20f0a8e6d1cd190e47443f791d389a2132c2f083c2a3a313442668f2706ee01d45b851cda1620e3c62b51cb89a2132c54b51b989a2132c8dc51c789a2133c01d804b06b631ca8dccac9236741dc1e250b197c6147c26884cb159242fc3e887f1078a098c13490b0a17f134426590be8c17182c13c51ad8e6a0cf28d3c01703660a0a8d2c01f00b5463e32f86230c763bd2403c193100d462e315862f0ffd461e19586510e2d191e2ce8646a2b3171c72e513387ae447602a911ca10715842ad85089e23193c34d4d63810a3c426a9cd53043a082c6b14efd9dfa070a82fc73f0b8e420c82f512180b2227288ec54706d143ee32b846aa19b0b7486650f98a0613fc2b75083a1060f6427750d3946e434c51550e38a3a44ca841c34103be3ee42e3873f09ca17e43758f1106821a5c2698327210615bc25f85ad17920b7418d50e1802a0702869c6231469432e30c86150e2d430e32987170c3211b2137c21d0fc2072c3c687a504dd42fe564907707853fa602a8fe8a10b14f40e050839e5a01340ef907f8a7a40b415c81c0a0ef1fcc3e9505f87b217ea82dc60f0c1a1c5a816c1df201140a635882ec98471cdc3a34c21984630840bf501d8a4215a22d8c64d0c9614222cfc59f0b61404674e8ea508223a1a321c64308f219d2806c19d0e823e6a4aec64f090e1a62229c10108f2114a49dc73b0d55118e31587ec86d7118c029836a90eb193c235486990d224ec43a825312b9400e2a187169fdb2f242b449378e82214a434c93704d609544344937926e095c4374fd78092006a7dbc53d0ad13ece28285689f23285c17c8a369f1313f428185b6809f0dac0278f189ef7012c0324f7186163eca7aec57f0b6d3cfe38386fb0be93bce38386fb0bf13b362b0855b0d5939be2ae85630d590efe1df80bc9cbf1ce479b4e5d8ace392e39b85fa9c8b14ec2b64e3183be3dc270ec1c90ea11b0601e85db0a1a075c3604e0f8aee087c8ab4deb92aa23a417889569b9f08fc5534d618e521c7c5474d298a2e3c6a567c0d7159d284e2c38a12900316444004d0b8ca6472a673c2ad05212e6e3298b9a8ea314643a843098a8e40a20a3c309028d0e8e26883a297db032c5f64ce5805e30aa4cbc541132d14de2f28536971314fc2844b7b8e4a137a3eec02b0fba0d225adc013002e019a5a4cb49045608646fd4b499aae08546a14ae58f2a1f1a56bc07d05be036c09e4ad380962e22529c8551bb210642058dea93c7294c56b488d911a2b4c4f1824d14f92b4e128826713ad2a9e0248906925f147c5bd492b925624ba54fcfb7120d2a2e04b80ba94e715040de4a6988ee2a2a529c47d15a5290e75081d71a1125b64ab82b112d925de23b897692eb11cc4ba44e18e523d742704a138a82383a506c927056224c2504c923125a437c498492ba10624aa26ec18f09b901e603c918a93ff417c5aa49f58a36397a4edcdb51b8a10446de497f96aa417c564491188223d02483c541037d240e0128f40882b105420e84131d3d105674584151d0923f647e8ce119ca104467348fd91fa10742098d2891fb346c20a8d1491eb180431445378a6e2386290856c913f2e4424a488d9272255c12a896a910325b4240896890cb08fc0a448639b4e044470d475780461d5c0d4483f805e10747a0481d8c3a342a400c5171c7d178e0c6818f0bc51fa64468aa708e62ac231cc2b10c710b3e01e82ce8fcf144c3e047c988d61dfa379c37d0761))) (q (q (ReplayFast.packedGroup 6 0x134628c857b0ea1133e3a88029093b12743c844c98032004407844ab845a457a241c68b2071119e0688c1a87e7167c37643f18e7e04621f5c17d09a605ac26c80c122350eb605686c08757135c26c803a875307845964385a15a3e921b0c51d0f5a23d2190c6310fd909de30083f084c71cfc2fa415f8612028c88e415b8c9e119209cc63323cd04d680385fa807714ec1b24001800213442668a95095a00ea08ec1390269018618590888077472c000c11d06fa098c030811d0076000436d84af0c7d04c60cd833a823b13342658ab3099a133c55580610e7a133455a80610e66047432f803b000204c424286370a4e148c2ee85e1197504c601d8001099a04c429585270bba0fcc25c8aa082630184399811d0cbe00ec00084b90c6d04762c080610e72133455b403b80c2057c3998739000200ec310861302621d04237811d090a18ea08ec6f7099a056c37884cf15be2a1c56e8321023a1f2a01dc13104ee00ea190c4cd099e0bbc17d82f3123a3bfc538427780c2057c399873d0e7204c400086110a0214147a485690972000431086f70dea13343788aa1156e2ad455c8a63055a11fc3388cab107a176431a415f8b0204c6000861100c21bfc37d83b906fa0ebc1d58f1880c3057c0988061099612bc551415f8b0204c625c8061099a0c8208ec4cd099e0ac45434061823a0184527411d895a00ec030c48302620df408e84b5095a05ec264800120b610240af811f0c6e125c29585270a46311c0308cae82bf04c425a80010dea057c0ad86f10996193c7c784ad0c4212dc13b4131823a05d4265870b075a11ac0988489146104c6385811d02ea0eb4236846b095a444208ec48307721efc2418707023a0d3c1b08455075204ec09880010c421bd40af815b0de2132c25a8277957e245413b8a6a86c30ee4379434f895a120a13bc2f50ef6202208ec001099a132c1dc8277023a1c2c1a7861108d2059479b8ab2869f1c2c2e48409000245041d4834f0a562e221a7c5c5000213343ff85270a460fcc030834f1569047613b8001099a132426583b91e320ed41c283610956119c2c883eb0a4617cc5598ad9097a0ee42778409099a29e44898ab5157203a42ec811d172a2adc7ff86b6895714ac1f5446787260fce2048c53195e10642058b991ffe328a1bac52706e909de1dc82770f7d0e1682d86110c1a05dc234427784ee0df4131434f8bb2313213bc001077209dc30887fe84c70004295852304c6018461c834f189901860308c0d18fe2efc2ec90be80c33c9c3e787e30fe201845648bd684c7000429185271906098c65d42778e16119c23483a90955000624184ad000104d609a801a800313442658a97090609dc0008b130992132c1dc87f7149e0fcc1fd8aa30ffe1ff423083610d6614241c283b31e3227840bd80990e2e230c357825715751abe26484cb0d5e1cdc55f862315791ff63ff83af076a0e140ba90fb0a111fde26784cb0fee292a255c16d02ea1ff425547f7890609dc1dc84670fee1c2c38383a9221611a23fbc3b909061fdc0ba87be8fef0ee413b8467090611a438283ab0f7f0df478c43ab82de0eac255446788ce11940ba870b07691ade72f864f23a9120e2668a2e87d70dfc2844277890613342658ab3090609dc26584b5157d09de24184cf0996292c1f583b9000228f43fb83b907d628f457a86b708b604ec40184830002056c26587070262245453587ff0c3e09dc07487be95eb0ee400083eb090628f4527845507f62b2e3ff83ae949f133c2658a4a947b134426584831479254e5ed8f6c827704ec4a94803890613342658a4f095e120c2658aa2890712b401d8b13090a122425e84cd095a120a3fbc3af1e3211541b0816f0f3f1acc25546b78f3e0eba359c6b30d6e14223f7c5c51e3114e604c83b487d7133426783eb1556134426784cb095a0df456543eb87d62c4c26687ef090a14e23f7c3eb0b0313342658ab28a73122425e848395422ae43118ab687d7134426584ad06fa28f207cc01101f10f1629c86530a110d3e2ec834e84c7098c5ee43758b0214221a7c4d1099630341e187f10fc50006000834f0a5214941dc85f70bc213342658abb095a2ad21a7c001162614945eb85290a160d3c1ba84cd099612dc25f8ab286eb2d9c0148cbb04560e3c63f8bdb17c203d45ca400180020dd41e2839318710f165d9852104c631321bac00118a62d445d980b309a2132c1e287f70f263db21adc0d31755098e26884cd099617841e187ef0fea3c9c410837509ea2c42030c4d10996474201dc4cd099e2aaa000c00116261404285806106b600ac1318b8706921f3c3ed8f2722f600ec5e58bb9177e2f4424f8455083e0ffa1adc061167d098e26784cb082e199c1a288030905018600085e1217d00ee26884cd23b500065898501000200ec29080610f9e1f64793879304c62cbc5808c0d00622cd458b8b1f093e2dc457a8be115f5098e3e887f109a2132c1e280af167e016449740618a163e945978b0100623ec201dcb290a1600945c38c9f0a0201845b88b95083a00ec20f81131955018626884cd093e31fc7d287cf1e4e0ddc03a8b6680030004589403b899a2a82000c0610a02142c26884cf000200ec0258b57068a1f3c3ed8f270ff20d6c60683eb18c631745b6826296e310ac7ff4b578002012c01d806109a2) (ReplayFast.packedGroup 6 0x205453d8a7f222e2dea26fc4df137223c44cf89bb0566061c57281da89bf26b48e084df10221e5444581da9307096c4c142e395a625742c582e2894f022488e86df094d260e132899c85c72b4c4ae90b5065a452c171495d82be3cb2171c15f0a8e3c3c08690d5040a1f7c1718aaa914b3e8c48a47ed85f645222cbca1522910b86184808915a644741708597079e2fb22cbc3090112057c569905700d244cc84e815f1fc21cc439f8316894f0f3c2fb42e180d244cc2d68c2281130c24196914b0112046429d88851c8a2efc8bb80a30ba214042908ff3021a4354170905700d22d6c62b823705120a8c7188fab08d2129c56381950dae0c5a253c4a9027a0c447df42e180d2022408c8ff318ae260c170825d1fc90b8604481191fe6315c8a7408980d242d47878309223a0b847d18c39223a3c3c17084a718ae42d4152815f2256165c1e88fe100ae25244a5894117660222253c2e1223a0c240af89971e1e405c5eb8547094e318c0608f19206643040ca82c707261fb2253d0b51e1e04345eb84691f4644748a5815f132e2d6c2a383d1202e07ec82c832d18b6030478c9033032a0b1c55f831d05d21bec253895d08090b8688e830902be42d44cb8f0f202e2f5c8958b5b021a151c2cb832d1ed62294563819b01723c642c682e108d2377c8cc9059136e22043518e05141926de538869e85c3265c0af911d216a3c3c0868309065a229456380b91e3206540cd8f6b0096452c80b8bd72256019c01a8547136e0b8462990c085c30cb413f82e112be1c5c6268742936f2ae46f948a5a23a0f4462d459786120cb48a5815f223a42d42a389971e1e405c5eb810d00d243548958c5d08d21b7c63f8abf114a165c0cd80b9122a0b1c78c8ddf0c3a416451a895f056630b46b989b6914b452c184832d223a151c7878bd7157e42d4086846900d2435480b899702be22942cbc10d065a165c1518c471229165e2cb8dde914b09740258067006a00cc03480b9114a2d5c4da8cb908322ce263fc6df216a3c3c0868bd718ba11a488e8069009644ac033803516b60c2480b89970a8e057c63180c1032a3c648208a71098e14b4685895e8dbf4474034899702be31ca369c6df0da61c5a639c3d107263c62638c22d063931ae2938b8698c70f4488e4c5d8096019c01a911d00d244ac5198c5d092e10244cb815f2386097405c8f1907262d5c59c89b498bb099c0348f0f142e315e0cd8f9c95731cbc55c8f1098a70c5c1c98236989b1a1c1c9852c987330e448a4c4790822a347da4c3987a240ca616caf50d45303618b823697eb09444484405a19610125f6c5f90bf614ec8074be3860a408249cc25712712f761eb85f697b7130c24b4bd78a86196c8bb4bd187ba41b25e7cec51dd610746f14bcb83123ea25dfc5430c9e45da5dcc58b05ba081a5d9c9491296435c4734ad38b8a2b4a5d5c19d1cbd2e662938698926b15f42bf871684a72504435825312692cbe2e38b2e96932e645118b4911512e7e4a2826911412e665cc889b04d225025ccc26704d621aa5cac5b30b421422547ce0d1c9d237e46f8265151d2e2618b822e970f3f6428485831e59165e14e859696fb1bec30f49798e5e1a82499c57d0b0640fa498c25904c225e2496ceaf039638b2471c92d124e238c49889330902451a3f6d057046e07cc18b862f0fd92dde27f919c951b433419b871694d329a454645cb83fa172c81f4ae188fa2b82460c64f11812dc638586ff0d4118be315862f0a112d9e1858fde96af2d5c2f08de496af3b1c2ee8ed68f971cec3e54b51833a03025a4c26512952cfe742840d1d152cd659a8def082e37d259ac419083a3bda0a2c0b3028a000a4ecc737026922de107802b0166464a449c22d0ee51c863908893049e093445b4893912609944ec4b2f8e6217ea594c6fd23a92c7e2e3808c962f1bf438585fa9627103c5f649ff925e2b2412e89fe9603071c8324afb838e24ba57ac1d5038e395a56fcddf1ed52b7672781cb1dcd2b6604c85c507ae3c6255fc7ed1573462c3178fae92bb04e44ae4ab78b521cc4812481d85de086c3cc449f893e2072538c42914e12ad684387e0955705fc05c8068875b007c1d64aa3847230c2550c5610b612a1e28285010ad129e60e08fe7009a3cb2538c6111ed1210e2e2836307690f7e1ef8f6a8edf13fc283863e8113099c12a846f0e5a015c53c90e520d228ac3b785e1090e210c51a808914e129e6133825501fe29c64a189c714d706b44f94961854e424a45dc8bb10f209ac4b048bb84ce09a445d4227844e2ce23a6c0ad0e99298e1df905a949f135c8474a4b8a0a14042b74a3d812e27d60ca915a93b71b1c1dc80c092a70f642fc491d812e1e02030c19700c124567b58913835a0b1a41ec0d101ed051e0a382e90d6a18fa404c51f19411df619180ff0ef9200e17f8fb88fff1cfc19e47fd861a46b23fbc73f0d551f8e27e85050c7d04a60ff807b02511f2e15c87ad8ca21a82360c5190d811dee20a89da8e67140c283828902111bde40e8b908c17033430546f58abe159428446f388d205fc06a91048de314444fa46db9d0e3a742098dbe8d8300a411589528d6f140c27f85688d5f0cb439e85c70e2d19c62b3873705761a8231ac32b020a444c2f9c6510545172684a81588b03401c2fa452b969239ac71e82131b19)) (q (ReplayFast.packedGroup 6 0x1c3423790210ba61a7484d8c11183a304c2058227169530761c7839b072a30646148b4b0d823072810c4431ef730bc26984d71ef6107c21b8495183e2dfc219865f0c0220fc6094f7b82fa05e438084d309ae05ac0b9870d0d3a3dea801cb37164210445874c6f8c0231bc41f4fff8b3617e27fbcb0f1e822cda74fc943142e099444e4be79e2e2f9a583c4d709aa2c1c7d38b20990b10cc26984d71d3d050e26b84d9190a10cc27e81429fe7110446c4fef845632527f2c4c306393d9e2938f669fc310d421f8c489fab01245f5c1df17d53f2678b8c0e9f4b003c85d4c1b886e306a7d1c68b16d13e3e11b823303ee0c5a7bdc77f18413da610f81c90af537c67d38c64955700cc07847158a7a15b2384c7150e121c046f883bf0a461a3486840eb805e2aac0754f678b061b9c11685b69eb3134c26b877e9eaf00a48714ad58a3a2b527aac40906893cae30086031e562f327a8c5770af22f048408ba49817135c26a8bff1f4e31e23fdc4d709aa302c7d38ca4845308a40d2878f0f1a206c7bb862909f21fea795cf1717513c4688d83e1191d3bde6248bd31dce3252600c113022a2c2a5fecbff18020e845fe4ef18bfe18043018ff718053b9e5b1821d17a53b5e3458ffa9d3f1a5c2484e9d8d2e0b1a621c03d00852fee300860318863c5c5fd4e798c9a192c3858647216d39ae398909e9cbf0bcc42e4e3d8b3616942844e318196104c1f749958c9e1a7223cc4791329383629391e49703148c31f4471945a28c42388a2a80a7014c5c04df580fe16341014df19fea14f41df4def8142006a6f2c04b18a5378e10f8c94893b08740568023093a3872258c4b1027930ae71c8cf3004a39646158e489bb344741ef4da98d4e1e144068ef8906f146c41b8626885f1c2c37f869a81ef00dc06a842f01ed2fb629e85230d0a3d0c82d88dd8b1614222acc53d17d9155e2ac84f10aad14fe29f900287f30fe430980e08497092c46e4d9d9b3a082c8374d9d9bfe083c6a447539962323c6248c7b043e17743a94d9198b602023cbc1010e5a1e5a203c6190942101a6c6cf430b1604e26b3c23f1ac308cc1644d5d90363f226aac02d198b180c87147af8f5e1fd41e34cb399660e72529c7070bf505c60b88a528d97062436541618a02058265ac2ad19691fb628b87ec941b00cc5064597865e165a639c09918e5298e2b98a62998300c47ab48c1890e2302170c73b05c1210e05088428de3147c3784cbb8e7e1d1a231c64b08c52f1e3968d60800300045e34cb9864636a2365c71f0d9505862828160996b12048b842d78b0e0b5a4c8c2a7132111463938450996712dc1c34caf857a26e2655c6ff02ce3e6a651d029062532862568386993f35041078df8990f082c10e8d5499070af40344c818a7a07847fc4c7f88aa42d2229c51b22b910ee321843b08a5317633d86870e2d260e2f385ef20b5238e38586ff0d3121566ec885511c6260a629c03500c9313635a86b9210521a62d685f88e431c844344c47821a196c5338bf8987318b43198ad0985b0af43fe49a1832a2682604c7372049212682b816f10912446300891097db07842b64bdd8b5a42da5d9c7370ace1a6a5bdcb1f0be92d3e39a86aa967f06545454b0d856628d20c3c2b1030d2b9659f841708163a7a55fc23704660bfc10344e1877616ec2704ab98ca21a72555cfc3068d29c6105821d1ab9294e0b98716942b147c86d47ed87423c6c7b38ba680ef01dc60445978fda165a42fc71f10bd283622180f693771f5c564457b804614642bd81a693731cec19e46718ca219c24dbc51b236d267e38286fb0d39260e6f884131de123c634d87050dd9238e2378a52914b0a6c0e0488b832e43f23cbc47720d11e561868fb88dbf1aa45e546af82ce408a26fc735060647247f744a78b8a0eba0c9c19305e6439a171c0a31e550b8615c833c83db0ae432882a302ca3e720edc4fd0a0a156c2c0415f8ca240640844089a2960c24196808915a60b840f6815f0e6e0b8c38b415f8612076c0448ad305c201a4899891d223a2fb439f873119ae06540af8a0d11c5057e184808915a601a404b90b512ba3c3c2a39133223a3c645f6873f05c243040af82c71ed609fc16a895f0b4a1e620f6cbd71e1d057e0f6808915a60c24196914b1e1e2f5c17082e30e2e1cfc0ed8a0d061242d4787808915a60cb48a58bd705c20b8c38b87310e7e057c4ae90d50a8e086c10e821f094e3dbc18a8d84894f0a947b582d504fe3614635900f1b0e46846c141ed81122b4c184832d22963c3c5eb82e105c61c5c39f90b5114a022456983091e1e0b8488e81db12ba42d41e78f6b21820b54490821b21d5076e184808915a6257417090b5065a452c02586df223a3c3c5eb82e30e2e1cdc39f81db0396071c25384df0be24024860850b0a4601a466b819500ce3d7c00e86af0f2a3dac16a8b4f0a161e5c7aa8db503da35aa3cbce791b663d4473f479586120224569832d22963c3c5eb82e105c61c5c39b873f058d1abe0e38f0f051a087410f88471ae636346ce841d1f46359c0648b0d0801137e4c18bdd1b22220a253c0351faa2f747bd41db81122b4c88e84a706120cb48a58f0f17ae0b8417187170be21cdc86085490e7e1cc438c86af216a257408686df00ae01a466b81950302137c12c879905aa0a8c15281db0f2e) (q (ReplayFast.packedGroup 6 0x26004839306de05ac113802f017a42e43e98f770a220efc01f8cc716e610c42ec8f7e807f02f407383bf00120e4c8408227005e42e43e98f770a2205e4020803f02e6010c2a6866719622fc47bf8b628083089c01780bd21721f5440d86690a1e1804021403f88de00241c99081044e00bc05e90b90fa63ddc0bc803f0082010e004839302d6089c01780bd21721f443a485110356153c41b85d90c061fea020c2270a22197c2a68ffb083e2d845f78f7f194900fe004836f044e00bc05e90b90faa206c3ec876b0f9e1fe4288814300ae032c3008f4d04ee23d471881831df604043b8400989ba0a3c576816b044e00bc05e90b90fa21fc43ea881b0f9e3c9c3ed8511035605e402183bf01ce0e845f2835d1e56001c0048041007e2fcc41f862906ee03ac2a6885f078513765e0828f817a0a3c0b543eb998e0e4c6444179844e00bc0bc83eb217202f21f5c17909f6089c01783470f9a3d4c204841306ae3b5c5f24357996e235464d417982f20d5c32f83eb0fa21d240b58227017a06ac2888af286af1f443a4822706ae02f40d58fdc86af05e41ab83eb89f62f941f58fa317a50fae0a184d309ae0784782435782f213ec5f2868b0d1a2f4c08a8bac82f30fac27d8cad02f2050c26e8bdf1ea2078427d8f2b044e146c3e784d709b2258c4b383570f05137627d816b028613641c98bc1074207844b143eb8fa21d246568179044e146c0b58b05017905e627d8bba82e7089c2088511194e1f643ea876b10360f8a0b5c91107d6137426984d7092a05f40bc816b02e630845e981c709f724bc11344dd87d624440a18b6909ba2f645c944dd844e00bc1f589110286015c26984d516d2137427d8cb7083a309c3e787d90faa03143b5881b07c6326c78b8c050c06126c7fe883f21be2aca1f1c227083a00bc071834309a613541f18f4d11ea111c57f44fb844e235464d8bd308263b9c59c44dd844e147c5e943eb9222089c1a183eb0a6213740e28ef689bb0fac46a89110a62326c11384dd08261c24298822702fa05e40b5817318422c045e944dd82862d6c1f58531122228345c943eb8cbe089c38084d309ae1c341f5869d091e102421b841f09ba2e3c5d08601167600ac7a044dd844e137441f8601183e2c0479544dd844e30bc5808be487d70fac152865f044e134c26b848f0d2e102421b80bd163606ac288802f06961f443a4854f1222050c02b84d309ae28b44d88a3087d70a94488822709a6135c65b8a2d14622f4c77381011672107426e437180920784823422786e20e6c1b883950e221c042fc8371044e0e541f5422786e20e3c3028395044e326464b8c77191e14542bb852b09f6322a302c8cf06e114ae1138371072a3264300814322963184225840d0a5602f48948441171a032c30483ee8a5711bc1b88395044e326438084d70e1a15243338699156113ee1ca8143197a3c5c6498427171a3bc46479129017a06ac27d8bf2875b00a48b043718286452c61a87110e02134c26c8a3114520dc462083a1077630ec8528a3286e30dc461d9081072614ac1d5c233130d0dc65a9822718b2050c5da851d09b228a48a58c3509ae28b41ab84d5145e2fec1b8878307321e247b68c5486e71414280856c844f089c26984d712223f842478c48844f0dcc0a1c3ab02862c3c1138af682870eac1d68b2502860a9438084d309ae1c341a18605166e1a7433585d30d8232f441946058756050c1d68b2511aa2c84205811515fa110c302422787562b9c11343ad844e050c0e383ab075a2c3c4978226875b0eb426984d720d51b061d58b371642400c3008b06875b197c7ba83ab081210d4219841f160e2cdc3008b2087570eb40a18227039a24bc360843708660eaa360cf75075b050c11381cd122224bc624839b072a0e3c6588c7b16c61b0464743ab82222e0a113c1431606089c08b8bd2844f2c0c0a1811116d2197c5818b791616089c05e868b22c62f945da8f2b0822240a113c54901c60f945a041439012089c1d588db176a321405e814317762d04581839b075a2f7a46dc80916822c0c1d5822711b6197c34b868f07ca2f94795841d1205236e5b483aa90130eac113880916d2008c32f869711b5202657b8809161e2b9e1c78b1907362cc43608395163920265738af7169620245bfc7d90f2608745aa4ae795ee0eac1138afd07ca1a5c5734b4b883a104c59b88d5164127fe4ff825b078d0eae48883aa942b1e2c3a48b0887572c945e983ab072a31243abc1c9125d0eae5e98b2507561e443ab8c4907362d8c7b68cb08eaf072450a43ab991e2f4c592875903921d5c05e83ab18ce00f4011805b015e2d8a3abc4d309b206ac62181d1187e144c3ab878b014e1d242a985d51e212c1e5818b0f00623fda419cb03081218844198b0f006243dc3ea881b0f9e03143ec8afd088e0f8c58386031fee126c8c44833960614742048441084e2bf45908601019618241f7844b1985182630084090ff220cc304456b8a0215aa585cbcd197a2de253bc47714ed244626984d7145a11dc518422782d605e4113817d02e624446008c209223134c26b848f086a3dea113cbad161605f40bc84d309ae05ac0b98b7f044e308421b848d16fe32f460f80230cbe2d2c3459163185e24446094b4b8046236e05e81ab03a2236a113ccbd183e2eb438084d309ae) (ReplayFast.packedGroup 6 0x9944e2483384660b6c11b483190620b1a412c3951d3513ce10e84f28ebb087441244f3904a13cc3ae482581661d86014876110111d7605980750eba2022405ca1d054e27e2404c02917791fee115857709a11fb609c80408c7318e453d47df8b823ffa3eacbaf0bf11f4e4b3847712d1093644888b3049a21c23e6c215050d1e0e2c48386895312a40b84771915e0ef453042d185a222ca3b5c51522b91d4e1948c4d00ed1c5e4c38245928609144e34383823a0e0c0404711864e1cfc113470d946628a41dd8a308e130dc461190088e03007c58a46f38e6e159c81246d3832a06aa326c2bd0ace2ecc44a864d0c9638f485b46cb92be160c1ce46c385aa377a360c5ef047518d6028804d00e518a63008e308c2f0b7c039460b883a202c7e18c268c13265c4ae83088c0b00cc05e4603855a29922fec53d190217ac3ef85090caa01da2a8cf9d0e7643540a190cd067d14fe2e3873f064e066c3fb80970a7e0d64634453fa07a1fdc84b85c70e7e0c9c16d807d088a3dbc10290250d0243e2299c32705360a64222853180fa01ca295c6511b59143e11f888889f714847de8f5c89bb0af43ff44d9864e07b413d821511b9135e26b84d9022e044c6cf44d999d6045466d44d790c633ca029c63700a6183430785e90be201da029cfb30c6d0026004805289ab00245f644d3801214fa24dc0091305119e0048d8c88a7002462e444d801224d2202c0090809112e00486d2888b00245464431801220f2209c0091e6904a6004812887d7002437943e58012119a1f1c0090c690f0e00490c2877f0024571437780123fb21acc00919e90d5e00490ca868f002482d428f80123bf213dc009230d09de0048aea844f00245e4421980122eda10ac0090c2d06ae00490a882ff002486e417d8012428a0bcc00921190116004804482e700244a7416b80123fd20a1c00919a504060048faa81d700247d740e780123d0a068c0091e9d03260048f92817b00242fe40798012034203bc0090e2d01ce004817e8087010c4b9847712e1010e23e8974808316c434e400b874200f45c583c6800b002c0028082807f00a40138d9e801313640a1822702d6002401f802b07ca2214039804117761fb47d88bc10f9e42041b88f2515462e92020c07317be010c4d9807309b2050c004803f07ca2214113816b00560e4c0208bbb17a62c2c5e08347089601d41d087cf0fb63c9c1ac84f506f1010e0218073807e089c015851f16fe0d2201fc009044e134c26b803f08122cec78e848f16c5010e0048b78808300241138b0b08162f4a01fcb41001205ac113814309b2147c01f8b6f0726232c5ae888516b2418c59c913107421f443f889fe807f089c0b583b90686164459c821500862d12004c2270082104c01f90810726002459c85510a662dba004c2270082104c017803f068e1f3c79283932102050c0048ba517be2d04618823906e100fe02080cb044e104c01f84d902860024442802f02d6134c26b84d500e632245788c75074202f41a380eb0f9e2a545498a91152e1134260807710be2a72039c073044e010420984d902860024442802f068e1f3c3fc807918f6317c08a844518323f545ff407989b2050c004888500f2045405e8c170d1a3d6205ec2270082104c01783470f9e1fe479387db02d6112c1d080bd1c6101e61138041082600bc1a387cf018a01cc0048523028605ac1dc834302fa320429e8371051a182c6028613170e1d4c5e940739f460022020c03f09b2050c0048885044e00bc0b580411f621f3c3ed8f2700e601e446a8c6518f20e8405e80e719022fdc601829506ae045460f407980e6089c01780411f621f3c01f8c89195201e47e44073844e00bc0b580411f621f643b2803f06de01cc21888b716e501ce8408227005e05ac0208fb10fb21d9446a8bef116e2d82020c03f00e60fac02088d507263292039c03f044e01cc6548f17181e01e43e78ac917c901e6064816b007e13640a18009110a31d41d087db018a3c9c05e807880e713640a18009110a05ac46a8c65074204043e787db1e4e02f403980e7180502f627c84f70179040646a822715922f32073c0c902860024062807984f20a34640404187d6235463c403f807e089c28d802f083a0d2c3ea881b0fb21dac31084d309ae31bc1f1403f807e089c28d802f083a0d2c3e887f10fb21e4c3e78f2709b2050c004888502f207140b583b900e6039c3fd83930a4201e45fe80410b0614f428485ff107e197c76a85d517520f1c12d8b5481cf089c28d802f083a0d2c3ea881b0fb21dac3e780c5001215240bc814300ae134c26b84d50c060324229880b04f620fc3148b6b03061c6c24d885723121b2c56d4073828600240bc84d709aa3e9c0248beb183e071c5e6403f89ae135401f807301ce2d1a03cc16b0772135c26a8c0b00f22ff41d08df081cf089c28d802f083a0d2c3ea881b0f9e03143ec80090a92180c0648401107e18a438d849b2312213205ec379000e0d72039c2270a3600bc20e834b0faa206c3ec876b0f9e1fe4004854902f2050c02b86011e9a23d46ae8e31107e060c3618856807f089c28d802f083a0d2c3ec879317c200fc2c8816b0772089c1a18ba5008742041ce404197ce2fba01fc2270a3600bc20e834b0fa63ddc3ec876509b205ac26980731efe08642ea88250105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc4139855707960ac47b9411b80ca35043cc80f10236388c1cb8e2901660e441d988bd223a091a08dc0651c5e0834078823f047a35043cc832d0412087c714889106f2389429a811b071a0eda08dc02b02350de601585110b060e342a38089223a42d471381dd073e01d41a48e110f9e1f44793874906f213d41eb85550baa19a47a38e330a4e2072448c1c500d1087e28885e101663c6c3e887490fe20f1c1cf821f1612219e88e8e24843f0714044821b8726091a032c21b043e08740328d8482370f5c2ea811a8f0f043c03944fb84b2096c459440194ea097c45f406581e213ec3c3840100c91ebe29085830bda07842fe90d50409100610d821d0b8e0cb4200892f1121100610e821b0bd614842c1853d0a120d5c6bf82151aca03341a38d870bda35f42ea8209038a096c0e48cd1190217f4044828d1fc6259c3d7840080cb13ec03283dd00ca086c10e80bf10ce07746b48afb1121219e10d821d1b06144c6be81cb00ca02fc0448d79160a20843eb8ac91e5200d46bb4065843608746c181cb119e0192154c95704be21c2032c21b043a360c0e580f109f6171c2ea85fb1afa41b439b873d00ca06b41548cd1016a182e45988c7132222ba154c0f10436087427d85d5039601940d681dd1ad235f41548afb1aed0aa61c883b3055101966be8867009202240328c531af200743058d76916f16dc196823f0a7a22da467c397125e35da140c2810a1122de2b488138b6203aa08dc11b07c113ee3c38583043a086c078832d041208fc4098d830a4213ec29e85b70ad2040420985b109aa1cbc34e4813843a086c07888131aee0e5c1c88d7d0766178488e8967153120762db8aad0a121cd45274813839624ba3e1c6d9068d1e1e10d8c868c1714d41eb445da236046e7dc8f4681e303c43cc811b01e208244ba820c823703c408d8798848f389c1d08e248237046c078820d04121dcc03d82470176066c46a80be86cf11741b343d78a22266a123c0f10412091c10642978736388a106cc9f041a088469e411b87320f5c078855302360824305820d0442352466585e1016a0a5c462460b81e2154c8ca811b041238a46a08ced016617840eb88c522f241b415e809087af03c410483d701e208246a0820f12e637e22a9ce2f044235321ebc20d044225cc69e42979a7a1dcc2c18015003201f410089350bf61bec46b82e882f314444de40f1843a087c10d8d8501e2086c1048975190d03c610e821f0436046c1048b4d190e36143b98583003201ec03e820101e205e40cd90971f6a0cfc03985b70df614041748297050d05e6078821b043a207410f8d85072e35dc6c181cb102617541eb81790a6a44746bc42478ee6004400a8787023505e628988b70aa503c610d821d103a087c6c28209190e1dcc00883971aee00c42c1820100fa00646c181cb169a046c8ca87c30e7e422c2f3817922f20af415b824701e2433c3e68d351b0e359430580e920c91f0e00c8015023608243e182b7048e3e240e148b79376208240ec21d043e086c08d8209190e36146c18d7d1bea1dcc0e58011002a01ec40e88b71f72199415e809120da240a45bc21b043a087c6c28d830396082464387730022005403d881d023646540ee80be91230e6c6bb481d9afa2074332806510cf334405a8870903b08244338067017d091e15e82b701220c9c39a87cd09bd046e123895f04121e644ba811b1039092e8ee8b968237091c3cc88cf026222dc46a820912be160c100877300fa00546fa824b048e389c4678131112238a44098ad9126a447472e811b1c4922de4af8209048e1e6486a8772848f087410f895f049608246c28975048e2076467813103ca40ba123c21d043e257c12582091b0a1dcc2c18011002a01f4100824700ce20742f288dc903b207446742478412257c10f824b043a36142c182010ee601f400a80111bea35ec4678131116e22446c1851300ce204c2ea8ad9126a44746bc8b0910421f5c1238397159235da123c8131afa397408dc11b048e258a467c95f04960824467897103ca25d43cc820912ea087c10e8d8492eb14f43b985830a42005403e82010a123c0435a82e892e325c44af82091eb61dcc3cc49718412257c125821f043a25c24b9cf5b0ee525c67ad87731b09259e6bd8d79074235f24afc24b12be327a4b1c9d7056227924afc24b190d25762b387371f9e19c4488c16b0385092e110820d0436092c69e49039e32446a125c2091bea092c4818ad90262086c1108d4711220cc488e8d4502360f746a449038496207609888128497082440e8773119e092c48885671205253e612869f0a4e16c249ac707010a401c8cb80e49223233c1258209103a160c100877300fa024446e89039eb6079246ec55d0a4217ac0bc8508849720742c18221043622441048b33067a46b439d85b70496236e29085271a9a19a46a848d587ba204a467c20910ce1ffc3e148919122086c1108d3e9197034c00d48b79122071c0e981d519da0dc4717489587ba16942cd908313b122468758e10910b22840748860907b12e438647838d661e0a3bac77514691dc68b98a348c7305a40bd80c08ae324ec3fb8118855318e42b8877105520b42023c047107917e637e870b0bf104f609e807290c7121c42fc0d7021d215e30986f5074920fe8b681a2907b08ec0314837849e) (ReplayFast.packedGroup 6 0x207241ac73b03da14ac7ce883505aa065c368831a929f028c29949358b263e0c006821912361cec8128de69237082404882631bcd20d639d823f04f514ce19a85328b5f067c2998340858b0b1441a8d728b270864055800d126a17da08dc72f04f502ae10c8e0481372e44247400d8016046c37386d50dc208242ac858304320cb42d485af0b260c0c7b780150032026c48d870b012200347ec88e31bee0cd414180730156187a48dc32d00ee235c2a281c08b27086408d85a91c09046e08d85930b8e246a08dc11b0432379a08dc593047e2f441048097047e002c2ac832d0b26066c039858304323e0c7c48acd02363fe479885010a52315c082810d0682125486a894f02fa28e24adc5c7065a1cdc2d880768b2708640058209063a164c51e821a8b27219c2c949319262256a407c46f101d265e0b581c0930725bc7d48968926b086c1ee8e04908f0a6c03b46bf8d7e37ea107cd45041e37f210cc8470b8e24d4423800b041208644c190250e620c524c1c219108e002c10485a90629169605980b51996082c6664219843208444238219035a06c42d28be910fe28041cc91588b4b16944c1440190aa10024c1c219108e06b40d8902302de171c19681e505821cdc4c182ed042a38f24c1c705173215fa2d2c847043206c4811816f0b8e0cb40f285a50afe0bb41e68f028aff15fc4bac6b50a1116962d288468433211c55b8219108e171c49a420d801e08324a7d0d3023e36623f9ca4f0cae142222ec2ad140508660058209062a0b740fd897508ba211c2e381b1035a2fa414b87f30431226e44d82a7112d1fce00582091fc90a5e14b8d728433002c104831d097e171c1968219129e280408f87f292eb025c423800b041227d418e4971950611dc542496788fa11cc544495f88122ec4202885488bb211c2e3845d126b098c48dc39920d911764238ab7065a002c1048315035a211c2e381e505ba11740d882c1216e1cdc34486990c9638f248cc61f02fe0fd40874917a07e1bfc355490f8d66477a481c4b520cd23760bf840291b71b8c03b44d389a60da246bc6590caa1422423c8471fa523562c48076908f211c02b84fb035a43fc0d88be9103b0d0440e48cf966a3b4a423cf8309f508964238d31044a36aa344c67d0d1201da45ec64f00ed22de4df8a5c914b35bc10e8e169123160c28448678732413a40eca35146627cc65a8a308fe7386c10e8d708f5f006408747999c06083c6a6475b94e2352c1078e008b9f1bac18e42a9865a160c11f82a888bf117c24a455985b601f47b7455785b601ca2a9ca7714f513ee88a8a3288bb0b041e6c6830d2a01da1e5c1d707ad0f1e7b58494814b01ec05243798c82441404042fd85fa0de475a866b1d5d0de6334866d1d65097e456825f14490bf673f8e7d0cce39ea006c5cf00190a5e14b90b714010be62a288a4859f1cc42fa80850122401c315842e8553204c2db42979f2a27b2139c573042a0a7c2268508848f15cc0398f13051d087e39786ec843713ec154420d802e3f5a0aec7050df61a6a078c0b511790196032815d121d019617c82f71235003638586ff010a02442be90050c5e1a6a005c0650f320e640058065041a1e64078832d041202fc10d821f00ca1e6410d80f1041a0824006421b801603c404b80c1032a19940328553043635046a485e1048e2cbc7c84247922e0bdc53e421b848e03c42e385fb0e6e1bec0058065044238a42a9809718b619940538799041a082414b85e10a223c6c3e887490fe20f1c1cf911d1c4a086c0e28b04848f01942a982211c52002c0788097017e19940538799052e178411080650a2200ac78d8e050fa207143a487f107ae2c141e3852f1c4a0e7c5d1421b9c4a14d428881791e3607543e88e110fe20b141e38295048e0ba47f1400b80ca1e6410680f10412086c00585ed0019002e032800b044235241398ccb016a2272139c06504361e6410680f1065a0824006821f8b8e1eba10dc0650f320e6410d411b865a046a10dc065001608846a68d490bc203c410d8ccb016a23142e38b2f20da232417c88b28437019400582211a9203c4104821b1efa11742e38b2f20da3e4210dc0f100ca08340058221216a02246a68d490bc208fc0d681dd1a7e0cc410d906d22b2289210dc00b0442019469f8547041a03c411f87990b060cb41048f47235a0cf440e8fdf15861cec46d82fd1231046e2938c6b0f8616da006c5210b0622da005c0650f320e64032811b19da1e6410685830016148429e850901e208fc1968209001a447485a90c1078a1ad4068881d1e8d00360328e291a82007c05687991c4a00f4006805b0eaa1d6c3ed8f270fb2086c27a84f11e36388c1c88e27048e2dd210dce2504360d72006c0651c4a00f46a0801f015a1e6410685830a4214f428480f1047e0cb40e2825d03a6384410f821506ae38247158393019a389c1238075078e1fcc006421f8a421a4c2f58ed4823701943cc800b0a42046c2f685588237002c0f0808900ca1e6410680f1047e0cb41048e291efa1ebc22e400b80ca03c46a087990412046c676821f1c460e5c00f80ad1c5e075c71485e107220ecc713800b10cd087e67680ad1c5e075c11c821f1c520b3c7128871223a06b40f283cf079a22bc7a388c3057a36c4463421f8a2202b40eb85e11e361f643e887a90e92)) (q (ReplayFast.packedGroup 6 0x2140b4425d822e35ca12cca35146236c44f94191810a41f4124877482d3230c12489e08293158c2ae87051cde032418c4135a32a0216006800b041204d40c880850a4205240b48e3b065a09620b4c521064e24ec39d8681089a05a42db4259926616dc37081698daa089c2b641498a423b52042c25d026a0524006816904120644042853d1ff2315c19682110112002c86a90cd04f6104c39c82591b2d05a60068209042209740c88135001638ec10083270b8624ea0a4c1491f06064409a8e04829305a412e8191026a003400582091c76066c49d80bb0d02024c1088149088909760c881350b45064609a800d0016082416b832d012e171c12e85210bda24cc81980bf018217f40c881950631097616b825d07ba308a12ec00d05ae247481e81350016082429f90f9239e0b1404490d5101e08146cb82d5122a125212ccbf904c2096412e8a6884c3098449845c3810a0402130c5c304c225da2e1c47712b1168e08c800c8aff279c4f542d7841204d438b4085810a478a101c7230ce904d60068203026a07847c1413584060824005800d026a0c9c87f82d70d6e066c10890a103c202ea2abc51b0a3e200473044fb8a7a0a3a24dc34706ae111a1ebc399017d0b5e290901d1f121b8436a8376843b1c2c37f869c84171ad435c86f4840704d427d40c9865201dc064897483ff15fc527417b8d6a0bb209ad1cf0207078400640638aae04a2006c063001a091204dce830cd23b2a031c82d00c61cc4081817b001a082409a85f501360b2209ac82d0b52018e081882d02f600341048063026a42dc04d8210826b040c4cd882c80c7018c2378103105a05ec006800b041207fc0488135064e1cfc7ad8893040626c43334203801a07a60f489e483ff018c2378103105a05ec00681ff190604d20ffc049043904d6081800d2329018e0318d9700c6040c0bd800d041225cc3ad4063820620b40bd800d0412018c108809b216e17d439e800d020605ec00582091eb6125410181ff0a060b540ee8f6b2355026e7ad814880c7040c416817b001a08248ca873f00c641b46b181350122170c2e08ad30c9a46bc09c86110092026c0724063841200340bd810312e620b43cc85d5038a0e5c35f82d70416012c03183cf003a2e8c29783d685af0824006817b020646541938973105a0b5c3cc83970d7e14442f3873f0baa071458488210fae26c46a98f5521a50b5e0bd83970d7e20b43cc800d0206465419385d5038a002c16b80490416018c29a801d07ad0b5e2f78c83177e1a6c2a3844d093604e47064103905a0824081809105ae1cc463e42d7905a3c1c416800b0b4608242fd82d68b4720b42d1910f020605ec02f800d0016065416b86fd0bde1b04060809311261d3c234910507ee047c3ad474f801a002c0ca80c10126224c41685a3221e040c3bf875a8b4708240818091105a002c2d187310dd617d22d1c20902060244416800b0b4631a42fdc73f0639168e081882d05ae1cf45ed42d7905a0824081809118d10b3e6dd8e931d363a0c0a5cf530e9e18a2081c209020620b40a584630b52475c85b414b801a20b40bd805d02060824005867121fe0c740ca8cd70296084485b870b010a170c47182d70292401c00c86112346043a0a5c82d001643fc006817b00ba040c104831d032a0c5419486710e6e052c10087730032024c06081ab0bce22f4087421d984a1c3c4ae4103905a3c1c41685a9043a1a0c34782bb21fe20b439b817b00ba00340058209062a0c740ca814b01920ca4100820305aa428403b801903560214081414b801643fc104831d032a0c54416873702f6017c16785fb1ac603040a59104859f0f74416421d905a1cdc0bd805d001a002c104821d0b461b9c16745a3841220b4006817b00ba1cdc10e867b21fe002c18a831d018603240ca889521421e042b982012142168c0b581ab021a04e4247489584223f3444a49bd87b62eaa35dc44d0b6d087680c869b0ca2070a100c58b0401083e35d90608417083c105821d1ab126ee293849b0c7d26ce2938b770b6d26c61a390ce93370034104899a906b460c51f417b82f6003441a917d02f600340f282bd232920d6006817b041220b441a899b8122098c8ca4835801a05ec41a917c8f5f00543d746678eb61e643338d52926b3dac85a4835926a20b4104839910691afe35f820b043a355a100c2dd040120d639f85fb106a02423ccc799041608746af498387023c6249ac00d232a05ee8e7882c82d305a40bd80ba92371bec52948db95be3d2241ac2bd03c91af625b86bc905b0034416452b8e7614aa2d7c6350375168e0b5828e84331b5c46d40aba2fe059c8508503051d003610c800d015616bc81e806884b73c1412d88d283231cc42d186d5028502ae0c880ab106a171c2d48262906b02ac10c8f831bcd02ae0068219015640f410d4191801a0864196800b05de16bc2e3903d2046059c026821b20be1cfc836826319220ee42c882f900ee1a9441a887112d206444c1483584b622722d7c2191331168e2e3832d0b321cc42d186d50b27235c03b45518e0a0b641514533809a0702006c219126a02242c9800d001608242a888350122246c04b85af0a66203c6cb84951ed60b541ef481d8a063fe2106c0150419154610482190b2624d4034819b0aa2164c49a8219041201a429f80570586) (ReplayFast.packedGroup 6 0x4be552896504ce29d203ec12f00f91a6638286fb0d3120de8828664906b2d7c7fe456b8a0a15aa419ce670f823622418c5131f5920b657a8a9a90432c344b641b7836e4052400c16b1729139e25684e71f8205aa23cc72708f1090e89280492246025c12147f783fe01a23f9ce5716723b423e4c16502b11d4e39b875288f30ac423c4799812636423c3c1e31d3902460f08090815708f4055424b8bca092a0b0c50702c11e0e005915684db002c1364275801609d2138c00b04e106260c48ef88f030f646f44709820e2302268c54500ed0e16204918e86b300941c24147825e051a110c32d06b105161108144884708ac268440f884645aa140c2b3117104ce09982808817102c6da840f1d09102e20584191b791b2e28386ca8ddf3a0c6dd841d1d3516961ce84af070d093641b824c87bb419476241ff878a16b4783861707ba07fc2d285610e1202fa2cbc5970ddd05c62f485f102e11d6e0e48d208e9f3c4c15146efa23e2a02370c6ef1a55182e11b8833062d07fe8e783dd0c2e1b8411d860b0bf20a8c2d281ff10611c5e11982d5040d1c4668281c91c2d1b861ee86e085ab08cc16a82368dc31b843fb86170b4a0f1405f85f703fe0dc47359035209e3032370c2950c1517ae2f285eb0a7a0342369ce171b363a0a360c1cb1d2d1afe30e91031bbd16961e285ad0c163c1c0d685a48d7b386c6cd8e868d7311bc3e442eb94ca0a9c53d428185020baa35bc0db00e519d64b4880712ad182e30591ce8ccf2ef48488f848c17320430542fb91d225bc17d89568c9b1cdc34d463d857a0c5a140c1f705020ba21fcc63b07f2433a31bcf1508d118d602f86411e2a05fc236407d80fa081a30bc5ad0789182e1ee85c28bfb240450b82fb146d17ee0bf84048bdf2ee411945e790d20f122e1c1eb078916de73780768b4b0f741b880be8b473a1c64a8e1a8ab302e405b80728a7f1fcc03b44819d9a04020edc73703b511f647789af1352451c4ce445f8b8e29ca222c635037d101e0c784748803075c0e58cf2862b0c743698314878b002c4c343679a12072470d435b934a11f44d4431b868e18f218cc9af05f623ba181c78304f50c064d389a885af328c18e42c5a38226b214bc927054e248a0b5c57302d5097e0b680811e25097638f8fba84b71cdc58b89d90a4e1a6a122c0450f0d089635e8318843700bc69841ff8b8e2a9a0f4c5b10ea5076624a86a2826b13f428286368243346469784111a4d0346195850911ae0854084400980120d9c03940c9a23a203a042c32b0109027e72b81d919e5021608686171ed501ae2038446801b0034566400b801602147e9400da0e60c0c090400b8016032409a800d01a201ac290808522fa408c04f907e8193002c068800d00d617ac09a8f9b02ce408c122400b801a077c006806b0a4208240058135064e0d040b485eb03d2166c2f28567092a15742848a4f0daa0f14064831a83d30344006806b0bd604d47cd816720460d042b381e90eb50346035800d026a002c104832703fe03442ac8335047a0d62106c8d7054507fe09a80d119220034104800b00d614f40b285210b0614240ff85830bca17ac2908225201e433426c90e083ff003429e813520be0c9c03585e50bd617b404285490412159c0d681e103fe0f0c24a877f1656231c457884b1185034603585830412002c09a8327001a14843b98201002a034438888d70385052607f916f21dd04d6042821b001a077c0428149026a08348644135801a04d42b381ad00d6002c00685ed010a0bbc12f88a51fa2182a0a4c149073601aa0a4c0850292086a112c32d0bd614844ad8227201d052609a806b001a17b40428567029236740ef81e1035a1694456887e829300342ae8135065a01ac290800b0412160c2848149001a021403581350aba14842c185090bd60cb42f28357068e126c20041ff865a17942f585ed0a423fa486081ff216905262b385e50bd6089425f84b90292293c24942258ace125c24a84c30292293a081c07d11d502460448bf9190101ae0818999058a024439d8297065a040c042800d001608242e385610ab601a4108806b09b243848668413020209746cb40918206003408c825b0422082404882c5052e040c006800b20be125411282c3129e043432d8fe914cd089614b82c520be003412d84950206292c042806900d608440058d7305ae044411242d79922065c7d2908506b63daa12dc103001a04646cb821104120244162829702060034005905f04b60b5c161894f1fd22fe216bc08502060b1414b806900d6365c82f8d7303a6220212dc08504b50b16081808504350a5e081824484c3135434e4249895a214209dc4ad20cd040e0428fd3020604ec39e905c8277040c09d8cbb077206b400681918ace096209dc00d03be040c0d68209001a159c0488085052d040e081800d0ace04ec16284bf001608241088201012204d4193873f0602065c03b845f025105a60cb8c90827704ec104800d0ace0244130413b801a159c162849508de08241088df5001608040358091010a0bbc8ca8169064e1cfc03b845f08ae064419a8129060604ec51b889d0e3e092405689df1f4223da0c8c00b04120844100800d0ace02440428d73106a06448bf873f20910b16104800d0ace02446cb81e904c31cf44a941e9810a05a424081e882d3))) (q (q (ReplayFast.packedGroup 6 0x2d9c17f8399046615360f38a37146224044ed8a5b14de32d453644e78fee0464242840910421dc41d144a380160b144168a08890b0004251806920e2128c1618089090a311a254cf610ab1128e161808917f200043fb811900d2002c38e840901221fca23bc94921be24f21d1cea11c360e8c7434463914e11dc45143e78a260f9a227c233109208da1d1c00b186d0dbe2ed8ed286bf449c3cb42f9945628c451990d712010b7e368863e84930cac0868f6b0ab23f1435f82df0c122e420dcc4a90bf504f635f8558827726141578920812328d44a1854d146501fe1ed8770808b0c9c19a82ff027900060dc8741000201a481980450cca024c2c483c480e32214134898a80cf196472740018a5e0002001c72f0d35000600582490fee000400180690f0e046431c8c5b04763a0c70b868b0f963a6c4928dba8007000c0008089049201143fb80671ade3a0c74c8e951a521f3c7928371012208e47be8c311cc6163403f813b0b4a010a033c2c7008a0afc19580010d021a4c2c2800300ce43541c384a31005019e0448f7d06e1000e00087f708c50006044800b049201141b7891d058e0afc32f832b05f21a543478069014e139c71b8e51178635240008e410de200ac29a83490f9e1f643e887db0eca1d2404180032326153c003806d00e201bc09f8dff0bbe175c78f835f00ce178c47b83a3208a1a9422787ea89cf022412484ad1d8e3adc6c48513039614d455a44ad801625fa17cc2490112247415f82c70fee2fe40348bab0aa62b744a14249837201143fb84e7049215c486a885101120be41c384ad0e19092641e88b900d219940498767049224ec819800b068201143fb87410b1222ba45cc069107a199404980452066092400587f70e823a9c2c489aa915f2c34495483d80d2022441e8f7d154e14e241ec0690fee248a401c04906e2359c47544e789ce200c3b3806890072504273c7f709ce200a41bc1390c5e131a401c069047618e43fb88030fee046441b883d117212e43f4483d8112046445c8049115d20de04488bc8e830e4c02245898466163455f4249808a1fdc2c4832700d243545ad8c5b0476066c41b8ac7006a20f44a3824900ce1c32124c3270476316c0cd8ac70586125c24987410cb616141c98248907b01a42c48c5b064e066c11d8ac70fee20f24a3c0690b120c9c11d8c5b03362b1c4a0c7f709de1c3249cc841078924ce6fa82ff231923568ee83468b0b161446a480397561c322c4c045058e0afc195806921aa019c3fb870d09cf022417ccf7d111906e61c7804480cf2eac8958ca10b0a16241e64045837201a40338089047601141a0893b0d561bf45334045837201a45ad8837006a40cc3fb8067073a139c0348c5b03720c9c0cd8045206608ec033808905f2448c62b8a6689cf12f482684e710063e22498c503157d139e25e84e72099249e5cf8a4690ff3b2c64a8e548ae301a408c86970ae120061d88cab075d1b9e3738fb483731fdc0dc83a908c60e720dcc52f037110160ea81c71ca106e6596839d073602243fb8069124e24743fb80690372019c3fb808900d2249c4a180690c720b1c47182bf051a1a3c34a8c5b04761f2c5ad8089001611bc0248295080a11f443f8409091e131c5c883fb09422002202c639032a130c25b8a9f091e10145c8492d832a2f8a493c8ff1247223404b8b510e191f2e5ad87cb00d124760058e831d2e385c48ac1cb192923be7fc8243028607bc7e048e38b6a0f123cbc94712921e5c4a048c18a262f123e5cfeb04ee2aaa297c943055e285a033c06900ce13bc3fb81b996a2025c446406780d218e40dc852f033600d462d80668a5f1f2c29781b9075223041e2823711de1ba434f88e302360afa460c7cb00d20f143fb8233046e230444648f78092373c47548ef8da21a62475c27b132d2306827884983de0c5a3e5c39b03730e743fb81b908c7148438a444b8b6a0c5a0dcc39d0a5e01a43e58089009201a411d852f10ea316c31c87f7111a025c06081950aa61f4c15f82950372112c38383c51b9e0bb42318b888897112c81f47d3905a250a225c00b054a0be415f844b052a11f44a18c711092446449645538fa6154c1338aae8f9740cc3e5912280cf0114033452f965a14ba45ecbf920011b063608e168cb33254762452f8fee14bc76a8521073914be0248069011208ec31c8b5b00ce22bc00e8033117240cc8268aa722461414297865921f60e7422590cf1472434c77a8eeb15de396a45cc00b058e208441685a28f37034c3cd48af8d72203c37e8705132d214e39d8852915b22a4435c94b127221aa454c8a9049e09a44e948a997ea22a2452c3b1075e3df40b38175024d225616a82888df70cac328844c8d9300c437d4319863226722cfc7390d91164e195859288c7118c2cf48939e1e3df243fc00b1c0e21fc71b81cb1d8d21fe59c8e0b1ca236946538ecf1ff920762018854855701dc2ac84a51f81040e2ac881d02050a5e15582968d97140c27f86ca893f12447b5849f1721214628184ff0ad9010e02188508e3b0f6c3bf424996a2024c12442ab855e0aac4c9447388e61c74133872b12a240ec4b4471d950229ec52e871d207511ce53e8ac31576397c53640438812259c021826708e62b82434c50123c521464f1897104ce010a10dc02b04351bee014802d1a6d) (ReplayFast.packedGroup 6 0x234c12b890487cb1a54727415987ca05623fbc3370e851fce37891808fd700f441391a509e225f43aa426984d22aba2bfc57f13ce27a23e4d18d11491b660e48c9486ef1b3c36c8376875f0ebc3e487eb07b63e623f5c3af0f9224dc7dc830d0d060a948d782b7097224a23e9c327056e0a3a36fca371462240436f8a068f930ebc3e483991f311f261d787c9057a1a0a3e4c7c90f97227457c8a308f930ebc44e87c9128609a451947c9856e09623d6c8fb1b6224223cbc23f20291e1e4f78db114211d9e15b91808e8306ac1034733833a2a2a38ec1b1047e204a387c4c30bf91be615d918089bf03bc26f40858ae608f40d781f101090bc65038a1705e224021d7c3d7076d02861d883af0142241a378d01722391afe1be8fc08d6f070c15d81be8d5b0aec14743b7913a285c1358a3283770c240dd8a73009a0eda352cdd71b3636922dec5bd0df1027604e8dee8d3301341da46959b363b12341ca33113a09a44a14153946609a444e414f82a6053c03946758022454a32cc0811e2918e651089d104aa2952305cea91b3638a229fc6fd0a7d05560aa8a208a7f1c14385853e8c1300ac6a445fb8e0a1c2c387853e86930d242ca44119d06104474942fb85f619d2298c6ad0dd901ee03d853080c7428403145e381a60efa23bc64f21d90c667b18d7080cb019418c4281850211da269c48f09a611b2201c40908061dea2efc7370ea60efa0a6c94d127e25240a688e68b1b10dc26345898aee3da22b8cd17015a362a2a9c57916450b461688a7a86933de41a4425f82ea097a129ce83125e385a126c24d04a50ffe5729010855f0d5c1ff4281855e0a022a7c525201106de2e381b68a9b0f3c88e44fd838e074c67844df81da4052258c0150e2d0d7e5fc835e809f1494896403b809e00ea254c47f1469128e68281131b75119e0b584448557119c155414d829a0622145c3670516074c1b3447d876a028482341239fa2048a1c2c3851b6a106c74542f9844e14220e7c5251da9027e521809f039e0be223bc877056221ba239c53d14f1106622384af1f4d101e2928714874704247f34385882e10646e2435f9e5e11aa195c03d136d0be60e68d2a85bf411c00b873285673c3c797887485571a1433c80eb068e2e0214bc1ff11390a2e0e38cf284930f4429c4243961a250a0dcc5251c8905f604b90a082ab28441798a5682a3447c51b414392060e7209ec16d0f91040e0aa815100e5035e27e9026812328d41598a35055a24f2042c01b0087035c35b400182060c9c021800100d243545ad80b902fa053c555404380020e54000806907b6010a035c7390f59010e3fb800100860214044806900d6123c2b88787190204f47b5408580d6010c000849700d20214347848f16b6092434383c5028602440dc86cf046d06e67fc85410122298c5a18236810b0214034806b0086125c39d893b0fee0f147b882a5070902163fb8085111904f6195810d027a2e42042c32d00d6010c000849716b62ec4237806907721fdc02b81b9057e090c34d842f0e5e3fe42818505050e04bc04290590a5e11ca042c06b0086125c39782bf21aa123c237806900160a5c04284590ef506e6196806b0086000424b8bb1091e01a405c80b7011204345c885590d7e3dac34a81b90732359a021c28b1902010a048cff90a82298c16f4043808601a4048873b12760a9403582aa85bf3fe40a184fd05bd0aae3fb8057078a3dc417c404385160aac048806b000202241dc8057057e010c416835f057e20b4327815b12f2184431f91270d45010e15f80890fee010c327815b12f2184431f84fd1ff10e1602b82f885570a2c640828b01221a7c34c82bf0e76050a145c0910fee01a462b84a88123024400087f7023201ac1dc8057023e0b0c4168476812300043fb811900d601a404483b900ae2fe42e980910c760a2c5a7882d10421e5a145c939058d0246035808917f2174c3fb811900d20a2c1558b4f105a28d40488945070a2532155c0010fee0464035808917f20ee415285d3146a02446f68ed11dea1074522840714810a2e163882107463a94743841d1b7d01ae000806907b601aa081c7f709510216005800102060a5c1028eff08f901ae03580850fee01a449d84a880d702140008069017202dc03586830d2a121c86a8b5b09460c9c62b833f048a3e7c14582ab061e137c25844e7873208da251c4c1000201a415f83c50656128a254ca171466099c4a1406b80d6130c260800100d202e4042873b067e315c1dc824303ce0f14242c2ff064328c416dca37140e1b1c48042ab84863fe42a082db055501ae3fb8085057e0cac0448bf916b601ac000806906421212035c68d00d628e4434810086431944195832109470a642ac83990986182a242c089057e2fe4005830109820a94261847c810b01a400083db094612140008069011212540428327026212a4891806902622d3c27382ff16ce00043fb80b9016e015c2a6891688ef11dc51a44e78002002c1dc805710f62632254cf6b021a2e4430e84a8810b13043fb888d0fee1d0c000808900d212142518495078a021425788ee810b02e405b832b1ed604345c880850c3a15647b0822e810b02141ef44a3800201a41ed87f702321214251877f0fa5128e0448bf9090a00043fb811900d202e405b83b900ae128c2738131169e)) (q (ReplayFast.packedGroup 6 0x194c487425d8d4e0972432cf15120d0f2e19d8b290679009601283ca908f1cdc34e4839a322081a2acc5730ab10dde52a81ff114d0be629382f906ed204e20f91648fa734fc0e48cce8657366c6758e1506563882093c127058d1ebe21a863e80f71ebc03d44998e760ae455c437ba13220e2045c6010115021e7b687910ec61e2479380290aee01d41bd9043010e126457f450fa16a3df4287453f8a7e11923e1c03d001607244134735821a1fca21dc52322cd0736300881b11ea189c38d8111087506a628e8023039a06a2373c00b11822c4236ac00b016a209a0e8c51303a2285464640038ca2000a28bc7631cc90d2628b83488797176c286800b079613d41a446cf80162e722f7c1dd000117963a884230f1613d48d445af93020e6409442f58d520bd45e54599946a0ac450d45318e5e157c2b2853088cf188c8054445823e24321e9cecd1e7d0c9e0e2800118650c5639f902485f31cc429186cf0b3217943e182f8861f0f4c79c4129800202fa077c0011f31024e019819b012604a4049830f064e00cc165819b0f422b1c05d8f8303fe03bc11b82330bde0b0c19b831481df024c0ff811901de024c0198f830022003c5ea40ef81de0c3c04980f5097200cc10880f5058a10dc200894281270c9c01982cb03363e0c00790ff056e024c22280d70fa511167c183271f6a1cd43688910861f00cc19381ff075e0c3c87f80930dce26ca187c1ff075e0c9c01982cb03363e0c22280331f060c9c165819b1f6a1cd436a846682530ae42d740ef864e00cc165819b1f0607fc18780ef0fee204c09484459f121112409c32721fe18ec049412983fe1fdc077803303360c9c409873b1e1604a41644813817e0f361ed811f092e0f323fbc3af06211f3621591368f7308748df421b8d92086a15ac7b905691be60f883c48ddb08b456646ad8a3a147c7454699925e367a339c39d11c6131a0fac233046e07d418b46658cca42ba32ec1ff0e19188e0f080008b3f12245d545938c4619cc77c45458052069a287d1810d32070a20bc41720c913ae0b787cc82531e8405d809702510c5614d890485af17444234277817e0e64093c201024e055c0ef809321fe049c07a84eb11f5032637e8b7c8157063c0c68a2081270f5c06482b7012602ac1088987012703240cd80bb01260b2c7c189310fa5032609381ff019209dc07a8195151642ba13bc0c9017e0f6c09381ff046e03d433a919b098a402c1828b3f0e860b5a064c0bf07a244741ed81270582032421283cd0f420b2c093827706290f366cb8986862b049c05f83db09920b0414d81ad07a207fc11b823314262ee43fb8076862712e407a4311861608da055c2c101563e0216bc2330bde143c16b427784ee402c04980ec85af01dc14d8910824f077c09380be85771c2c46941278732049c15b819b21fa0f6c142c3b904b1049e0938201801608dc4c3419d8bb609c2093c19d024e0f120fdc395088d049e7818233024e0b5418b91a7050a1cbc43d8214833b1e8416583110b26067404b900b062a0c4c16b81fb230a1c720cec59305760c4416586f90402067435685450b3d08063d089870422080405583150e5e244400a8865079a21d46cb84c108e1164e18882c1035a07fc85744eb8c2a08cc0f981ef062e3e1c38e40e981d22422188c127072a164a093c2330f420b2c0ff819520160c4459f892d012617bc09386ed0a060a3c356829b09d601da2c9c52d0466164c30a81b103e607bc11f8813062d18560ff91388b2708cc0ff859307a2284a2c9c2c1053608cc30a82c10a5a07fc18381f705ba164c1ed87428c2b086418b446188c2150c30a865c8ddb24b482946db8dfe1c1c376440b88161b6a2f7c0930bdd1fde37187f6843f1ac410f46f78dee3daa48cc4fb03c9155e2ab8e3e922f015400d49078bf611b2482ca1300ed0dbe1b78ed089d713ac3fb4903875e08ca370c51d104d100620086e08b5f0c9c1658f830b5d23ee260831c916b06340c588b48f9b05d4070809c87ef00641fb86368e23001c8db432986521f32360c533204513f627e8710880b101436048f78b5a0eba477c16b038504ce00c8133040d04d609a916b0f3d23ae2fd846889a306f45398fc109a122964528a3491cf06d413940a5847a02923ceccdf1ba207446d045558a261e742aa48df8c262e520f4c56103d108a636282288cd719ac4e144778e7211da055c16f0155234e37e895e917b05d448c437980be0de226cc73b09b113362668da883d31cdc0f4425b84b617da006c22d0019014e29180528453145411443cb804a0f2a45dc33d06761bfc886465982da05d432c483f805220fa3bacea9125e38a2076c0ef01da006a120c00b0482263a12bc7751a9e095c83e48b9822a045c6714655a3c23a6a084c5050caa0422457cfd91e59104636984111d3517ee37e85fa914b275469d866b8cd619b477748a381363b1a17ec2fd146904b60218282810304b4040489f94a2287c12a89ce90f70aec11f80e483773c3c17181ba81430ecc18480a090ef21dc013802d1a9121de6d280291a7121be45d88df12f51e5e0d7879690d306bc80a4849a02a070a41ec1e300010ebe1d7800103ba0eba23dc47b14e91096212889e8cef193c33b4803802643623bbc5350eed0ca6194828287bb0f747274695803602744c1457f8afe) (q (ReplayFast.packedGroup 6 0x27da218c431006602ea2b9c1ff0c4609dc08c431b8e620c6a109c2130f5509f62b9827c80f715cc03d41278ae6049a17cc57305f114fe2b9853e84ef15cc13b42d78ae60b5a3b3c573123104b62b9812c89a315cc26841598ae605620a7c573029d177e2b985de8bc715cc2f142af8ae60aba18dc573063512ae2b984aa855715cc15540438ae6010a081c57302051aee2b986ba8eaf15cc46e45858ae616123a0c57311a912062b984808c6b15cc31a472d8ae626ea122c573048900262b98008843315cc10c449b8ae6126a15dc573057513ee2b984fa8d1315cc34446058ae61812029c57300a5114e2b98452889b15cc22644318ae610c2209c57308250fae2b983ea878715cc1e143bf8ae60efa1abc57306ad0d1e2b98346851f15cc147471f8ae62b1a113c573044d08562b9821482ff15cc0bf41018ae60402075c57301d5039e2b980e6817b15cc05e40798ae601e203bc57300ed01ce2b9807289ab15cc11f84d4831b06344b0471d9172221a23bc3e1097246ea130c5730e7211dc244826088cf025c233470f8022006443442e5860a0b92169c7c70f8a1ed43dd82d3052518be40687bb0c5d1bce2b98e790ace1bcc39b85c70d360d1c0d886468b6f16dc18b43498aee0d221b3c00b06ce168a357c5c71f3a136435746b58ae6171c24087fd078919962d591090b6f15cc2d587310b6e17d2317d05120e917762b985210d0a19e42af844d0c5e1aea23ec5c51efa11f22ecd0b50e12245a181c561060508ae2ec8dd10d6a371c69a822b0752337a115cda10cca374c70e87910ec619946e9870f1b9a36841158e65000e14640578827039236822ecc71d1b9a15242ee879d0cca374c2ec871e8e3b19946e985db0a9217743ce8da10cca374c38e86b50712371a38fcda10d6a371c3328dd3071e1c766e587fb1a6917766d086b51b8e17743328dd30e1e37342ec838f1b9634d42bb8f230846208c0e28f271bca1c745d3470f8d6a0e546e346b58d6a37443328dd31b421b7e0e58de28d6b1b7c3118cde8267142410386b502651b7e3ab8da08bbb0a5c2ee8dc70016368436f8dd10c461b6466f46df9b42002c2ee89151b8d17760ff800b135617746e686651ba6176c6e8862319be34d41c48dcb093a36822eec1ff0cca374c00585dd1355199636f83991b9a1c7c0ff870f0cc91c7e69a83991b9a02cc00586df11051c761d08dc88dbf0e6c6e388f70dbe36ca387c623017d1b961dc89048dbf2bec6d046658d9e374217bc987142e0bdc48044a78b8a00ec25345bd9d563ac47f78e2c86f7121c0ad4325864a16f2172c1ef05ca05bc1bd465383de08ba0cbc197057d185647b8232874714f41d1460da00e171c084845e84c72c7c13145cf8bf618da2a0c51b06b107360e683ee85fb0bf4284453994ea259413288be8a5307fc2d6888287770eec625450f8e5a36940108cf08a0b1e3c40d87910c022c4c045400d80c60032269c03723790fde00983f6899b0cbc09b430f8e7a0c3a10dc343043502960c788b4809b0134052406383fe018a255cbb109a505de0bb88bc87af21ec0f242df85be3f9a022c30b00890ef63b381e4865b0cb438e4383802a0e0a156c71f09990526156814885fb1414329403b8a7600ea155c52305550bd669f8c951ad504de30a8136852f07fc11b8063045d093e09582ca84930bd4363859120a104de09b889c82fb28c4514870d077a0a5a072c943138e093c44e40638a5205f4072822d1f72188c0318249097a26f425f83af0bfa0bf20bec0e50b0605f485540e581ca0f1213ec277057d03961eb83990002017402f86230b66018c12485830476039446b89a304fa377c7a483af0d3e06b445290b5231a23fc32e40e5847616cc03182490b0617bc00090550092188c34f88a50cba026425580e5230214e2255c90715a208fc80a850f07fa23aa031c063228612aa031c0630a5312ac032c3991f2d018e1cc84ab047e12ac47185ef00ca08b40f7813100c61644639865d0b2e1b7a032c4ab11c6018c566852900ca15047be4065800219740e2903300c91506639911c88b7116c85a40658b9e01943ba44ab89560e642c190a10cc912ae11683af026244e2236c001042d042e7db81e4812b3c0428481b5050d01f62fd85b10929018e433807d00c60f5a03ec58300fa268411680952142402a04ac4c300c712fc0858583091e0254031410b8b0600440198773125a081a04ac195002a0254085874080c7123c0ca846d08b2018c3e685c880c7160c11684ab00c511b62478bb10732471411d911d08d909261eb862300021b9429381dd0492183c3d7860f1f9e433a124c39b1ece0f5c00081dd02621b9430682490e1e2d0a124c3d70002149c30688910a8e15040b58f670dca2b340e2824904122d0c86784090e721974305c3990c1518367b383d70002077409885730a4e1b94566805f0c22183448781ef03e2025c8a1823f068e1d0c3438c390c6e42d4124865d08e2219c2cb83991d59243e30686130a0a0f5c000805d00be070c4d18399008d0bee29782fa921b025c56849098992232a396c023005a338a392c72d0e4a1c9c53d472d957a1cb453f4511921239442888e369213144c28f8ec6903b102440e49078a8e3df2482c0bf228923ee05f88c491eb071400048d387160b8a460c73d16f51a9e4018c1a8ca7) (ReplayFast.packedGroup 6 0x149c1cc86510c9a246c12d895b0c26042216fc2a502d22082139c53d0a4209ca168c2d1054a05a4002882085a30a9439b8f4b000a14ba162c0050bed0a461ae83a107223a42114c0f500710816031903e83c7234c1f041958dee1bd20c8c11906e63c3c31285f2828b174450986f0828307fc1e88399078a284c11940f191c2359a04ec79f106d021e07a8195086101be204875710a9014e7969046809f06f416f80d08077438410240218e6e09ec2c5908306ae3d2485a40058042013c029800506a2159c04386170bf211042ae802100760b443bf403b8aba071430b80210ace2c7c0298087000a01bc01d85f906a20e3c04e403b8bf207fc1d48cc900760e3c078842723460d9201dc3510bf2002c2ea8519034e1e347bb8f85071e0b4401d40f19dd23b9476e8d2d074203c204ecf19094e0fdc04e406f8042369c04380050686014c00586170baa2a3c6a58027068a352c72c8e49087e199c28a8e5a800b159c04385e70e7e1cc438c80530812110400585630aba008430b81ff0baa0714257839d03220aec0028a8f1c9e352c71c8da71f9600ac3ec87d10aa61d943d487f11c02051413a9067073e0f2451f885c800b102400585d50d92366c28c8ec51b1631146ed83870166108c3e087890f223eb427c85751cd203143b187f5028214248338005010605841cf806f1cee0f2442c80ff04f10646261800b058a06440d08317022b07bc09b408780a6159c2208b1f0016158c2ae80210c2e17542f88395093614242ba8087081207141c581e304520a4410d8b231c3e04546d542298ee238e20f1cd9b0e063b4c74481151bb9021e2b1855d0ace2c7c2f8802100a60e5424d850907721024220800b0c2e17540e281e30716130c2608229058a06440fb81c5045206440f3832080a7159c2208b1f0ac615740108617038a0dfc2f880531cde01dc1ca8053023e0c6c04342bb9cb2366c7694087879e07fc25a80870576005c40183690a95014e2f8811f001617540298381072a155c42a83570a1215d4467859510561e4c1c38cc11b4e107472d43879b161d4471c4381872a021e00585d507160a446c58ed31c72021c760437f8ace110408f802106fe0784595437f83fe22842b385e70e7e1cc422081ff0a92047c05288b31186231c46482b10b250d161c78e3885ab3b147278bcf1b35068611b81a085a3109c8d186370702468c23481750fdd0a466cd8e491cb233946d34229801630ac6cd8ec11da6162468b403b9dbe00ec1d48edb0daa347a108c157046d073618b82d50639068600582c48323084411982c482430a443b98a1a804300842f886170b6e3cec0c840db8c02032c0e640218ace179c39f81370d8e130c2ae80211eca159c2f3873d0e7e2c7c21a841f086e16dc0f0856303fe3fa485a80a31086068406d40218ace179c39f800b0c2e16dc36384350aae107c21b840903c2158c0e285d5095e0dfc09b823900420d146cd87d90f52313c13840218bce1cfc0e28557026e08e42ea802102423b2c75e86d51a3500866778da31c6a38dc05a8021007a09c4303805a8243179c39e873f038a04dc58f800b03fe175434a81210d4a143c6898ec91d8600f42bd80cb0e8a15d42bb806d070e3afa090c1370016155c0e2898905a200e443480c70daa338468a8121005a2ba430082290f12438c3fc847907dd1a560e281ff0baa3aec75b8d11131215ec01c870f0aea219480f437f8bce1cfc7be813681b73c64039837f0072142434a80db01911e1e01e86e08d8f159c22084968b6f159c2208433092d137e0ff85d5046e08cc03082ff03ce218444c88ab0d8e0dda10ac21511290a163fe832083230a141ec83b903210a161ec8285223a159c0f08617038a203c2a542858ace139488e8495188e0a1222eca350f0e180c3d686c708b9048668c81211b35110639e83d90bcd013e0058441009e159c2b1902d03c2185c0e284df0f9a4474187811f06cd137e2b38563205a110426f84c91401137e0b480f4899306b409b44418992002c2b38563205a078430b81ff0f7616dc2208237038a1f3488e902b09bd16de0ff85b68f7708cc2dbc8830f760c62264c00b0ace158c81681e10c2e261c11989cd0ffe20bc264877f216a0714220854a89931b0c0b48c9105fe05940b384c91f4a342c568883889bf42d488e80550b8a1b0c8c084df03e607bc2fd85b68d873d243618f6a8f7712e4162454b9b2e1eec6a58cf31c72396472180ad0a951eee64a8d171da615c43dd8eb886370c6c31d48bd852e0f1245cc3c5116b1ba414b488f8582223a1a7c16b037d01260f2804911dd0c961a783248efb0d3c3be4785869e32e2054c34f01511d2e1a7874a8dbb0d3c3c246d18dba1b4403b43d387a609ea060c0c101321972448c00b0e0121ee29183470a11132e49a87f2869f0d3c265486796ce03d240fc53f02b62c9a265c4cb146113de28d8c271e821f4427b881e8913122439c89949047002c59e44cd847213323fdd0130be6208237bc58b082512de26184b70dee123a36ac03d0da91f3617a871b015a1f347098e150a96387a3e6cc951d123a043ddc5190f851c6e6808c9519d50bce3118a8b09f50a4650d8a0b05e6292207dc2910e3603ea3d7c73d0be91eae1d782368f3b0dcc32588468bcf2c7c2f34775871a02020acc195025605623b9ca351322))))) (q (q (q (ReplayFast.packedGroup 6 0x415c1fa8261155228bc3e58a07142e064c518431b8c42002c0f08005038a3ccc0ba816502da14f416882e305be09443b3901d043a3cb2171cd091c360c643c38e8c85bf0a740d6813703da0d0440742d18e6a42d207cd1d903c2071479980f8856734fc6b584171ae103e600582f500da002c1408b850a3a20fc0d1813f0f2203e43b187d708121c041a58d008503002c6758e13015a1502139c1e10a7a08cc0a687970a4a00e2132c17502ca05b4009801906a630e412342519ae61f32118c523000a014429e8569227a0dac7a48190844f221452f826b131507ee29e80d10a4600142b4805102ea06b456881d7021e06443158611103d03c629e85c701e1075e29184d50c5a22ba017c02f005a23ca0dec50309fe05320cfc227029906468c084d50fe506261d6875082a714840f2414d8ade00142b441099efa1f22080c73d09ca1d1a048c69700410136439885b10f221b43178188807701340028001078a082401d873f0be2185c01081ff16560a046848d711d463a5414581691c3501664108122809b001402c802100761bf439e853d009a3c3c85a83c503de236a02cc021000a00ec37e873d0a7a1bc4026c35f0efd00ee0ff803b0146013411183c48077001430b87470076188c1e280210b8e07fc82b805919223a7a02cc00503fe402402c88db01221a8c3b88943113a067c1328a1680b3059427683c5041217543bf828b0d4604243fd87fd029900ee00285c700760ca400b90848077188c00283c50c2e00842e390090a9e0a7414f852300ee00ec0f78551046100ee2f188db077e377c42a879b0fd20a2c4a240218b8e1cdc02c86170ab61584010803b0fda06f413d858b1ac100ee02c855b000a171c08081910572054c360858b00763e948424191878a01642e386810ea6120430b8c0d0986008201dc0590b8e1a34010861718461cdc841835703f500862e3805903ae04042ad800500421b042c586810ea600ec24085610d66064482f8853098d064602c81d7000a0afc010c3c503ae01642ad85610b8e0404359868d1e66185c61180050e6e088c0108191047a0abc1288269829e03d2128c39503d1088e30b823283d3215451541d780b2158430b87370b8e06f432883d304f6211c307863e837b01642b0855b000a171c36082ab133e256c0f983c480b3171c725873700b106465fc82b282a701841e240759f363e741f8403f807e36ec03a83951b6900fe69980751b6a0ee401f815319ba01d41d48db482a7367c03a8db50392054c28c8dc3072236e4279839f074244746db41538392002c03a8db50eba36e41c881691b8501d603a8dc302a633746cf88f51bc501d6005807519ba0b440c841538686054c6cf41bb8a76034203ac001038a01d434c8db4832332546cf4075872e0ea401fc07519ba23d46e08dbb0bc200fc0c885f71a6602ce05988c4832337046dd85e1001634cc0598529118900fe6e080a7007e370c0318d331b5e1f9c6cf403f9b7634cc2f08d9f007e1b9c27a842280eb37046dd85e100ae02d403a85f711f501d66e08dbb016a075c2f0800b072234cc6dc80750e021d7c3d1816b84e2133413a415380161b646da40d188760014241409983fe220a038c75b1c9d01661cc9024809f0f1402c81c50002013c15c8c32809f013c0e281bb00e20264186873b02d60bfc35f4099809e071478780710b9a1cec19f8167076a06ec1c6823680e3071402c804f037600040e081bd0a663cbc00a801711260e34619837d04a1016602781c50e7609a41118f9b02ce01c402c85610ab60f3c79d85a90fbe3c3406881e909a101660e2809900e2247c428853d1fce06fc470805880e3088c134804f038a054c1e7807082a714f480b873b1f36059c0b2833d11261efc0f684d904f615447df827306664302038c3c5038a013c29e8715080e09a480b82ab0e76088c7cd81651e96026400090790ffa054c2098fbf06fa0b8c0c88c7f095e01c416888fd124d0b460e481d31b3d054e027853d04d2405c155822306821cec04c81c500020a2c4ca81528447013c39d81c505720b441118893071606ea168c6171e7509a602785d10b8a088e04c88a8842b0e8c00b82888133013c0e280010132066c111415384d2118a027c2d10e7607140a981db009e0f142fa9025037a06fc2e08059896207b2027c73b05be0cf41688153068201641e282ff0ac2076c0e280011fce194402785e902fa13f202cc2df02a60b447f483c503b6158435781c50e763e6c0b39085002e171c81182ab19760ee435a816506823d2c000800b0cbe07cc10a8fa51542420c34e85ff0786123c20484df00b20c6c68787d31eae33aa18dc1c719ee336c67c876b19d10b7e0a9856105a2076c0e282b90d02117c8428f330a660404239875321c2005c359858b00760946022823682a728cc0e2800104a2054c7c189c685a3071430b85af0c2e0b440e280010e760ebc3558341223613f2168c2c5038a000439d82d10bda30ca168c6ab06820f82162c8f7078905a605785190a8a209c3c880070a2d04ee2d682c48213042415281691399042630b82a505a24424084813b03661cdc2fa8c250bee0e9c27284b682770b441528737204a3cfc0248109854a05a416882df0e6e042479f90250bea17041a780150d9a002c09d4109854a0b7c39b816905a2404c32886fb0c9a) (ReplayFast.packedGroup 6 0x32040678167170e2b447968d7310fa0654091831909da0d6a067d0fd076d021603780530812005c84280050a7a070c01f801300a21404042864b06a6105406e861907fa44f40678739220e13a40b940cf83c61f2c37740858a020072037c0170a46102429e81c3002601440378fd9010a03440a6819108161a1407388750d660aba042c52306a501be29e84090a46004c308835301a2102a029c017190214f40e18053012e102401f900b001623b2029c09708ce1ccc05f82971f020ee41778409007e297c40380e880a3033c0b6816509f60f14042806f025e014c0038f3302ea014400980d9020e010c09e818516ce0b940b08120827b28d401f854913161c8c09e8161a2a21dea09eca4121e627da082ca3513161c8c23f884d180d014602880cf210a05b40b284fb078a0214037812f000e14f480e8272819f01bc08281ad019d0416082810d010a01bc0978053000e3ccc0e7856b080628aa097c0511e6614f4002904703821de401d406f810a0f140288f330a7a01bc0029047038200ec0868781091d01be0428a2b010a014c7998007007e01440378489025e42140878565002603641a98414825f3ccc029806f091205d40b281050c4604f405d812e827b014c0038f3306e6101c201412f82ca43f40d68a3a80df021402980071e6605d40b2812f021a123c24c816100de1e740f0813c82c302140ba8165080e44a409ec1ad032504be0978053078a3ccc003803f00a205d40b2816d0a7a421464084fb0aca2b44325813d0c3e267c05d8f650f96078c32a413d878a0594028816d09f632040298f33000e00fc29e80d9021e2a2c22c87cb043a212401c83951d2a106c74d412f810a014c1e28f33000e01440ba816502da14f414e8043050e217c7c58283190213ec54585010c361124244836d0e26131c3cf837d07160e3c88d82ce810b02140978051078a188c29e81c1020a411c0038119036e153c01c412f80a2001c1e280850a7a0704082829d02ca05d431180bb208e07b45a490c7036d021604280cf035a188c0038f3301fa04bc67589f3146a001401f85490c8a0a4c3d8883b0c8a212c089820308a229541a08a22825f021451a80cf035a15244f9812f109628c2097c0fd1e66014400383c50c46021406781ad146a27cc32282930f6220ec0e2803f041200142a4834102c212ec07e864505261ec441d87c5038a00fc0168209034600140ba8549027a1c8c101812f0cde249408983f51a021494568413d944629644c8818705de04f44854161805a068c08780d9025e293451187270c8504be3228723040619bc089851d0a0a341a067c0050c463ccc0ba816502da14f4147810d017628ec1a0877f03b20532042c0050c4605d40b290fd032602142b28005038a188c02983c50412001c0288f3302ea059429e81ad15a2192c0678177133e18647b2848b0176078c3e58410819f218c0b04085878a059487e8565000a188c029805102ea02ec51d81ad15a2033c30e885f06f60b441a88084819f192c0b280511e6605dc219899e80a73ccc028817502ca014c0678623025e001403a81d721fa064e05d8a3a825f10e482381d70076073a067c0532252148c028817502ca14f406781bf000a02ec0a690fd1475033e799853d019e148c068803b0ad9033e0298523078a14f40a6826503f5014e1e2805102ca05b4029810d020e42140fd84fa80a701440299085078a148c0ba816d02ca13ec568853d019e18b40a640cf8a7a0344799805100a6043c06c8007081628aa029c10500a6033c7998165053a148c003801d0d16102c0c986ff1f3604bc00281ad08f504be306812e8327148c00e868b0dfe3ccc29e87ed078a15f41f440cf88523052029c5230a7a014c342814c80a70a8403b853d10f6162c2c2825f000e014c0f0803880a714f4150807710f6162c028817500a501d6291801d8a7a0532003c53d00a2001c8238f3300ea00ec7b281752046171c067801d0382043437c83c503e616b43c081930462308c23e85a5093d08c629e85f1079e0c0c24a4193873a10dc8ba407582ca001c7af817501763ccc028853d038201d45a440f98a4208ca00ed0470a4a458c01b83c50076405426987b8800f002c0f081c51e6600748b1871b1e66078400e81c50a7a03447b2916301f2001c70a803d1c26146c3a68d3e800f3ccc0f0801d038a14f40688f6522c603e4005851d03261b84003803d1ada0d6474041939e6600748b180ad095a35aa07cc00b1c42343c74786ad063e23e200ec0cf1e66059429e801d01f21a8c752814d21fa04dc0fd83c481f300748ec81e1019e0144799817502ca05b429e80f905be1d9c0878449001600140e2825102a640740ad8b870c223884687831f1aea1fac74740f9838a3ccc29e823106d6388474583ff20c900768ec800b03c207140288f3301f20074086913d05bd03e63108f330a7a386c74382e306d60ffc6cd401d80a2033c08784491e6605b40b281e10ece476407c801b06360714159801d0c42002c002853d03260dac1ff82a90c02098432f8569150e142c19482811b3633aa194c62107fe384c0d287890ff23c2489d8e7085033ccc15980ad20ca1c4414042a99c32419474242619eae3d0470941939e66078411f816502ea02ec00281c50a7a09442c88153203a2e1c154858321fa056c327832d07f6)) (q (ReplayFast.packedGroup 6 0xb7459f863c80f702a40e28033006e003c0f2853d038601ec08780bf1f0628040958c6304a104ae0a9814c821f043c1dc80330152079403d853d010a3c8400781c3078a08cc0f781e7000a001c190410f806602a40f2807b000a043c518889d1fa20f046a7410f806602a40f2807b0a7a021401b800f03860f1411981ef03ce001454380b3037a001c0e2800b021e0ecc5b68411050a2802087c0110b4a08a203dc0a900660794002800f0a7a070c0e283c5001600dc03d90b320f207bc329823300ca04ac1f0911b081244d4369407b806602a40f2800500f60ee405f87ca80f702a401981e5000a003c29e81c3047207141e2800b006e01ec0f38233202e01941f0889d197e043c056897f1b11043e66a8d1319821e2479282130726347203dc03301520794002800f0a7a070c0e283c5001600dc03d8233202e1bc403283e11bfe399c6ad8cfb1cda147c05688f880f70f14054803303ca1594007853d0386048c0028007038a002c01b807b046e26e42cb80f50812182a03dc03303ca15941e281f30b62048c11f8005000e14f418b873b01ea10dc03d40a9801e02a4019810e81530f1447b83c5046e04f418882c3009e0bfc1778093054a038c4a8887112aa23a407f80a8827b0afc019800f021f4214076cc331285029621e872c800f0f14019812f01da029400340ed878a04bc076810e825f1fdc5b340ed8022003c07683c5025e06b41e28b67026d043e0198b49014b2cfc09b40079692004400780ed078a00cc09e814b046e08bc3d58153014a3edc11e810f000d052e007801101da04ac10883c4827b004400780ed078a00cc0f2812f91b21eaa095c3c5045a04aa052c72103ca14f40e140078b22003c29e81c30a9203d405283990726053c1d9800713da0bac44d84e104d62862087c033001e079429e81c302561354009823d0912043c134412b878a2364117412383e60cb2075c6510aca03aa090c4950069041e39d82e103da09ec16c85e281f70e1401a4031919e2cd46ee841b1db100a607d803100523622082c0f50cea32ca07dc6091c6d03a605b80b900862b5c2ac829d0489009e3648d43004e368a05dc11f0cee11c2015c3c5199e088c84e8209045a00ac05d873f12660e2c3a3402b9a1a340401585d50692340a05dc00503fe09342e381ef062e0e2c735407b80ee3f3c155869c803f1dfc24a801e80a701ec0fe848700a501e603c86410175039e00288c081bb04c406dc0df078a28d406e80db10820a94518846d056e272a06fc0db21fe000410b8a3081bb0c2c14b40db878a136c4208769052e0bfc185817d146e24041248a0681830ee406040d9950e40c2068c5190bc9033e1cd8200818f14d41f340b595960ec4308861309d502ce291814c815f07140008d2280ab01545f5409f8d2e153a04cc66909ed022e443871d09450216290814c80df03d452f803e80b704ac05b89a102b1014e09c869e806b0f1400fc035073200d42d68053003e3a1a029c053105a386c1048c94806b386c75180351d0e014c36f8ea0806b0e5402985f7003f35c402d839b1d463a5400f8d090d4600d4029835309721974750800b010a20a464e806e810b0e7c3f28ba700df0e3c748405b9d2a014c75085e1016635c2029c01f1a121a8c1b881e100761c5200fc0531c36007c28f839b1d0d007e02b80530632002c70d8d71003e208c3c887631c3620241c98e9080a7002c70d8d7100b63a8402b8ea300de014c0e2839502d23a52037c05706cd016e037805b1d2a152402b8d71015e17dc372405b8a92015c04f83c50412016a037c08500de3a5405a800b01321b3a042cd7100de3a54057854900ae07ac372406f8b2201bc1e2854900ae027c10485a280b70e542d140539e8a342402981b91d1a00f470d8023051602d436a805b09e214643aa8ea30fb60a42029cd710c2e3a8c684808500a63a42042c3891d2a07fc68480af051621c2037c3971d45014e24e8e1a80a3001401d9046805f01440178053002e42140e2853d19020344005808480a300bc0288523002e421429e81c3002605341a986850cf218b426a842d0272075c22685851fb205bc2c780e104164552017c053190214f4037800b005e14940a6808b104a00fc016865f002614941a98d5521c6180406383951d25031e06f842119fa044c739408b872a385a017c017190242140e28053001600fc0178e2119d6384c26b808b065602b469f408b9c2642d489f844902963862017c017190242140e28053001601bc01f86ad011600bc59c86bd02263402045cd9b1d1500be237800b002e42140e28ae90f1e206c3c487f9190200bc06385490cc2060c0678d9b0da639c406f8e850c020d8404583ef01f611d42728a64819f33145b2916915a901be1dc8053002e421400281c50a7a070c6408019002601bc292814d06a612e42ec8f7d017e446a037c00b007e033c85a844900de38847098f530f9e1fe43148e19227e135a037c06f06aa00fc2a486ad1b362ba474587890f1e02143fc913f01b63a12067c00b019e02d4037c06f19d5033e005832b1a02384c74086ad0da9021635e803f09ae044c037cd9b1a01014e0378409002e4214002853d038600fc2a480530aca14842928415010a08f40bf844503320412042cd730755014e29e814d010a14f400b81c31fb2014c2049085000a) (ReplayFast.packedGroup 6 0xfac0608c510d720f7204ec3990726019c1e285ad11ee130c22185a10b6642f404ac0411f6e0252020c73b0081025605f84ef0d3e025488d88a4812b02fc40083b3077a22b2032c40900ca019e1e288f710cd0196204839909de0e4c03286eb078a16b42d085b311ee0c2c263806721ea1cec0b18041108a1f8c3cf40678dd61024277863b10aa03ec25080670672025406087ca812b12a45e74067946a13bc355819f0f9619aa032c3c508120e6427783930b5a16d42d988f702622d9c4dc833b0ce622ec08f8163223604d45e7405983c207140028523012a03b406c868b0cf21a1435d80f100b2157c22687ed10ae1bb426586f50c2211941cc860f00ca0274104839b0726055c01c80b508e2446c033409d8dda041418b8f9b02c60e4c04e4105841e20da032c341097e3cdc18b816305d90166002852301da036433c8685089a157c31180bf00ca0f4402c40f1800a03b406c86790d0a11342af887b01e2188c0a080be81e3001407680d90d0a157c33c844d10f6148c35d80f1049608fc11740f1800a03b406c86850abe19e422680950a46215c34587ed195e04140a380f501e1041604a80050a4603b406c86790d0a1aec2268857020a42d411783990211041637a86110d16056c7b5819081e317f4113822a81db001417c85b50bb90256002868d05f20252075c50704fe081a048c3c5012217b411b40918122185c65d40918122001416340e383fe2232042c0850ba600d2054c1ff1581021631181ff0cae193c32d86fd023215cc0a68085038a2d3c29280a9109e0f5488e8a0104a102a608f888e814b16c435040958d1a0362049c1ab025901ee2de8d8080ef06bc00d407389ca37ca008c0110705009e10d802680d7008c41140598e821422028c5eb1fcd01367d28003121101168908942804b036c3554013817e316c1bc400f8efa2062003c45d0069000e0268013026e003c0018007008a00940098912808b076c35b803381223022003c3c5000e004c00183af0066113c3d580250536359c10c4033826e004e0018025056e024c02888ad00060f1402887ab066a0cdc01280930066004c008847705ae028c14c804500e50146001802505720adc01983c500260044026823704660bfc02885e921f22afc17f80511e660cd439f829b047a01dc1108045894a0112028c73f0bea0c54444404d858a000a019c003078a23dc0198003004a0f1401b8011046e08cc36590e902ae014415b82b9066e13bc55f804d01ea1d1c215811905320a6c234877f080101461198237022a1b2c18b820702861b5c37182d6809b08dc05f82b705720ccc17f888116560132001c07b006603b4001834100f600941e28013001e01640838119149601ac44a83c700a1016637f87070a6e359c1a7400380f600941e28013001e016404a829f0006411c07885df149601ac44a4003812a000c2e140958066000c05f807b169101660198003017e01ec5a483c500b216b405240598066000c05f807b012a30cc02c8870812b00947b58037216a01ec00890f900d611f42d281048007000c04a80a5000e03d40128651078a08dc03d84370982110c22781cd07461a7a052c3c5046e01ec00781db037e43a40104095800601ec41080950a9a0f1411b8025006600dc00780a9014a03d4249830507bd02a6005805118661f32052c02507b2109204ac07b1042000c0198037023230cc1288007078a000c1198237004a42d47c686c2800700cc03d800301da01ae2909008800701ec00185210bda1c52001c0250ca20f1404a800701ea000c245806a80070f140128651000602563268c250b560292001c007006630cc0128651077201ec001897905f5000e012803318660ee403d8f3d00060bea03dc3c500f616841e2800f0022004c012803303ca01ec0a9853d000a4074071822f000e1bd404a80a91f8a112c7c6849881530094019807b02a6079429e8005203a003c0088013078a038c37a8095045e001c0f6844a812b06b4009800f012a02a40bd40e3835a08b42c191b50416025417480a982da17ca03dc03303ca00140038025035a0f14008807b037a2afc09b407b878a08cc11b803303ca14f4012856500f6161c0fb84d901d60c5a03dc03303ca009432883c5046e06b40088233177214f438b86f501ea04e40714025878a00cc00780a9004a01ec087834103ca14f400281c31e420214003844e821f009403d82c1078a24dc189407b80f60f1447b80330152043c01291af078a003c11983d70f5e001c07a81370976113a087c0250152001400380f5097603d403d83c5015200143d583af0d021a3401291af0c7a07347c7820b0dea038e215861e80f7009439c80a9235e0f14019800f03ca14f400285650386001c07a8f210916113c2d087ec804b0f140548123004a04ac03d82c111ee098a012c07b078a1eac8748037078a048c03d82c1025e03d42048033015204ac1d7810f038a002c0718771029215c46cd80248293229c0c78a350292225a012ce5719e6009472c413d8a5a0bf2095c07b03be02a2091c07b0152077c03d83c50c2a02a403d82bd026e02a4007803307ae01ec1e2803703de08f409580f518722f741d787ab0a5a048c31e412b878a00cc054800f07ae2f74003410f81520f140198011001e07fc14b82770126240c160867d0d1a0f5c34486d11772))) (q (q (ReplayFast.packedGroup 6 0x2c71b801f0252071405f86231d8e00a40138e83004a3adc09b8535035a46c41f34025804a02fc014800b1c6e04a40e286231d8e429c3c687a503fe029c11c8145033a08147644027817e00a40058e37025207143118ec7214e1e343d280a7058a2d5c0b54025826e007e09483c5033638dc05381c521fe036c098900d05fe02fc3118511003e2d5c1168832803f3a0c0ff80a91a9e3b1424a904b1bb1006e4518a34803301ac0d4851900273b2c02c8ec88013045c762400787320024119801308de0024003862300321a7c16282c8803301fc009c00900260b146b0401387b60f140098019016e00240038623085e3cb40ae8001012a000400990ff0156006400d80b70012001c311842f1e5a017402f83b900ae07fc013801f023a156407e803520d2138c4f68811102a1db40128043140a27144f886a9064a1924405838b0cb1010e1538255138100d651081550069009e0ff80a7178e28843958376803f000400990ff0156006400d80b70012001c311842f1e5a0ee402b80270ab2093c18b8597003e08d407f859113fa280c12e89fa804f004c00c801b016e00240038623085e3cb434f800121fe0ee402b80fd003e016c1778027144200d61759036804f000400980fd21fe00641dc8057226a41a2012ca03031a289a00fc0ab03fe0c5c2cb82350b22227c31c825d20d2280c1538a26803702dc00480070c4610bc796815d0002030c1768acf0ab100661e2801300320004311800702ba002406182ed053a156200cc01309ce0004003862302ba10bc05c80b707c6190408d8009046602dc0048001002643fc3ba831680270f6c51883db002600642f783c5139a007c392800107a20ee402b9069207603f42ac80c305e2376445b401987b617bc00989cd17b600d2009ca35002607fc519401387b628c405c85ef06760f1417f83d107b6002402b8cb513e6376424a801304650046227813680130e541e28011052e1b8c00483db03ce0ee409b80db16ce1212008c025026e0026000800700c6188c29683d107b6017402f80b7017207cc0f8890d003601e4021817f17360324004861f0e1601f424d81e88013009400380010c461c140d685ef0d36280400f40078096002431d84c30022035c1cc800100be02dc05c800700320c72003c5ef0096002406b83d107b618ec21a842907321aac37e91a30efe365c4c3804b001218ec21a839907b610a406b83d10bde1aac37e91a30efe365c00081c5072a102415d8623065e110c01384af0986004402f83b9014e08cc17f81e701d2001c3a7806d00a609d43d387630fae020c1a68d8a80a73fc4832836e80330c5c0fa844f0186091a008c00100be012c004863b088602e402e85c901ba10d42fe800907b60e641ca8001038a068403d4009917a014c272807722ea012c3b7800100be02dc05c87e30d1e19ec34390ff00ba07fc1e880090c6a00640088ac51ed6284c0e18453068e21240fc822480ef10d4029c5ef0002014c02587e300ba43c400090ff00ee44d402980a1006a000487f805f026e0f141ed81f1017501de00090ff0991014e1ed800121fe01dc09c80530c82172c09b4053800217bc02990ff016e02e41f1913480ef014c00090ff036a44d2029c5ef006a188c05083990002017c05b80b91ae602740d88c39035a014c03b8709060100461c58011010220da050c00121fe188c09b81dd16e240fa04ec00121fe04da04ac72f0091022e178822a809702e405b84c50c0a012c31888b512721ba400588ed05ee08aa025c4c1229a22d41e6400987a2000402e80b701720da4004854307b60f44628816d0002093c025805f023a021e2638429086a11a2042c2c503c901d6346807480e7000c05e403b9a2604446eb40178a7a0534017801703be025418682c70ac22232017c0f9002e00bc14d8095047e0862017c095002e077c18682be802f00bc00b8521046608fc04a81ad0aca07840e2809d0a4a082401d82510e360bd410c84c1097a02b4230808507fe22fa01dc21900e6116c7be8142805f02541868136802f005c2b081ff013a0254186808b0a4a14842808185005e17a410c813700760404260848d0a72196c22b877b19b24212017d07b0bf208548234017812a046400b872f013a149428086d7014204a40a080970982086413d84131456021c327802f1039028604a830d1691027604a830d013a15944e6409d812a0c3429740958a4208da045c521060e08da00bc5010a7a1cbc2b290471fce057c00b82890d620c1c1f9406781ea262c01f40658e5e14c4478404190f61a14059401380260e6c03240138736004c0a9806700821cfc08540678e7601060208153078a16b408540419f36059c35581530082140c28385a10b362e1c1204041813a016402040658732004c05f806709de0e4c1e285ad0116028488d4013878a0e641c9806711c6004c2d985a10b5a01940008095108a016404e83a501ae02941e5853f045a132a052c001038a082427791770efe200488d83e4813b1cec0524095800207141cc839300ce238c00985b30b4216b410484ef00821f2c3b882d48027082427780ef21fe018c3558c5b04761e640cd871f038a017c00986fd01820fe488e85b905a9019e032839909de0e4c0338443078a16b42d085b311ee000c04a809d01de43fc3558c5b0476066c38f81c50dfa) (ReplayFast.packedGroup 6 0x5e403189b4802f001c14b83430052082400b911d216a151c8e2912b003601342658f6b00c61b2c0e1852d027a17ec3cb87b71ace086406a858d0b9d006e003834300520d0c43f8c9504a639446d2841d0131005e1a1887f192a394470b8e410cd21dda008c0bf000f00440038b3f003604da008c017078a006c1cc8010802f22e426088bd003e006c01083c5140220840d689630b3207fc72684c501ea0e641ca83db0046196c24888d1006209542ed8a5f002e37b2011c08d0431008636b801f0036050408d9134803f130400d912f098a0e6400383b9003e0bbc010812704fa19440a082188043201c037401f878a1314010912f00360e641dc81ff09821b6c00f806700de099c40380e320b237aa00fc3c5000e0e6426084c5004244bc00d83b903fe049c00f8023100e37ac13382e68047006c07a8a5f011500861e2800704ee0614897801b07320e541dc84c101ea01bc01f880714560bbc20a80fb00ca204a00fc307043d00763bf81208037001c00d801d01b607944a1401d8036036c193401b81be07fc08c8399072a0f6c00381c50036047c24b83d1223a152a00dc01f000e007400d85230d561bf40cd839507a24474409842b0f420b2c23582f308320a8a00fc007003a006c1e8911d0986148c35586fd03360e541ed87a105960bcc53382a3009a111a00ec07504ed006e00381ff01b6042a00cc5d120b100561c78ee2801b000c00680ce8027149400e400d9fe6000a004c003001200340578525205a00340578693038a03dc799853d00ea1494162803700261f54203401381a60a54466901b032e024a006c405075213f2004c009038a000c47a8d2309fa149404f853d003100260e28003001200040e4800b038a348c27e8ce300ea3f9c692828d052a205c41a8cfe801307146d280091ca20ea427e8cf1013e044c03840098a9202ba001c009223a004c004800d0a7600540018019003604642908ec90a463b2c1e290b5003e224c051810d093200bc43786c51d52040c227401b8012004c0448d13001a14ec00a8003003238dc0e485211d8a3fa4010830f110100662b680210299000e00a83c500121bc40f890b5002600340dd84551d8600644498363051a38dc765800900260224689800d0016008c0e4851d034e1e24062801b00aa3a0c01d80031195006e76586011cea033413c4013801a004c0ef8e828027002485a8015078a006480b81f103e617440518009001a07846898e37002601ac3c487f90a7611240208ecb0036245c78a802501a6035473a8ec322761034762814f1f19009600681e10075006e00681e1000600e200cd11d0011005600f889d00120c240068005141d00361e281eb00120f14006801516ae0b1474186f1045a3aa42da81ef066244640978a16802b00347638019002a07146c482391c6e1f843c687a504e202b40ee8d1280330f1400680091d8e36243788015038a08e47418e3704de0cc4754822d1d920ac4068400d803600341e28233040224cc1ce400d858a3a0c00681c51d8e002471b9181216a0a347b5801b065e00640128d890fc20ad43c74025858a197c7e388a28037007c51d4019858a00248c083c5216a3dac88e81b503ca007c657822f11763d6c0758375003500361848009878a003400c80091d8e07ac5ab801592d6072c71b4009803e009c00688ad001220f4689800d0069002600680011d06344c004800d004e411c00a80190bf20e8c1e2802509fe1c5a012c019001a009c82380150bf20e8c7f38e831a26074c77985d5004a401c2099008804b00647648027001603ac73385790af638da00cc00d004e0f1416280190a4200942ce8050804b0034013801f115900661628e83078a0034013801f1d8e07ac0ea886a801b0f1409d8019001a00940ee8e82804b07140138eb7003e0f14005803d1d8e14d402182ff1c6e009412b865f0aa90096152802700160f7c022865f0a5607b40128805005a375a022c2a50682007c2bf84951d89010e75b803d1d8e14d41e282a50ffa00340e28027003e002c657833d0676095c37e8165134638dc28881a50f1615543a488a316120e945ab403d801a009c1b84019804e04da006c00d1d923adc6898e370a32362405687c2801b00f40028d13038a009c162815300b23a0c7658e371f6e0064009853d0cbe1e443c787631036045c76286910cfe113428485ff0c4e10246c482c51d06344c1e2800b015a22443e08fad007601b4733813f000603cc0068132807b02147638d131d6e002c5ab81d11c6d00d600f8044804f38dc6c48029004e00d40e281c90002344a01ac2c51d923adc00587510f221d6401a81df03ba3b1c5ab81d11a2500d675b8001233e344a013c0271c6e3a0c0e38d89003e00d468980ad10e100d60008027804e38dc74181c70052362411c8eb7003e002c01e8ec70a2200940d681e5214e026c33687890f1a1e2c76287f90f4a1d245848b570bae1a9c2938dd7006a02c45008e830cda3b14331809b078a30f43fe8341081e3b0c06584950c06125c2248a37055a10241f6403d838e08e400f800b0026069c3c687a503c206b468980ad006b22c413640279d6e002c71b80291d06071c32f80251c6e3a0c0e38d89003e009c43880ad0c46344a013c1e1004e344a009c5190a3a004a013c1c7001600f405688e4804b3adc0638ec6803f)) (q (ReplayFast.packedGroup 5 0x6b4092913513e627243e387b501fe001c4c8910105a628d451681e70b3e405c000c65d0001002e000809703fe0064855870c8013001c8278900800b000c005898701b60d040cd80c10001000e0048003000a0392004c003000a0f1400480690e7e018483c800f058a0c543a38091061a0cd4119800d058608f400690c5044201cc8048013053605c401c811d1f7d003e0018005078a0024034873f00c21ffc6488167204608b418a8747072a250c0278243113a00ac05687d2801b0b1401940098006001474f4003876e000c3414005878a16b40018137035a000c09b85c7000a199460480e722123cfc2fb83b9140204dc160801d001a0024518400da0ae07bc0b781750de216fa004ca0102a2201c50b4003878a000c004800d057a1cfc37985ad000a3cfc024400da1fa059415e91af09ba1cfc002867103da14ac0da81b30c26096c1e282ff0c8e377c79f8581079e18cc255400980061cfc0028b1f04c60b14648816500120f14162859d0b4e239c106400980060014131873f0bce0ee4162834104b1000e001800d001e00540044003801a06b415b83410005003e005800f1f720bfc4c3400f8016000c83c89a880130034518800d0012002c5148987113a28cc5038a35002227cc0478795031616ec3918901146e04943548784801b0f14006800913ba41e40c78a6b064603fc514889d1466281c51a808f077616ec3948645102220343da86dd0e960b34673400d8016261c15e89b921fa0604445800909b6446c4ee8c2d05fe28a444e8a07120206b451b808f024a27cc0078c6c8013002c4c3800d001200568d78a30801300344ee901703ce42cc0d68011146227cc5038a3512021e548778a3700121eca008c937146100364ee901703ce42cc0d684db0f9609644298c2d05b500263de907480072aec6ea88c28003001c05f80070022000c1cd8623000e00440018009014e08240008d951ca63bb428987610029000631180070022000c00480a704120e3c0008d931ca2133c7704001800e0044001838f001a21dc31180a7041214340008d491c8e26d43334001800e0044001838f001a21dc0048209214e1e347bb80011c1e363a000c209000e0044004800d000621dc853878d1eee1e94286838f03fe029c3b088310312378409f806d0002316c11d85db033a1e0c32082390aea1c5c07084271315004600888f5002200040ee82090c46001c00d82970002017c023805d0686005c88e90b50a8e4714895801f0466237c265401f8ed2001c0ff820900c61b2c1ce837d0dd220dc7ed80870e8610245eb84b30da5006e00383430a22029c64a8d491ca239043ee85351bfe) (q (ReplayFast.packedGroup 1 0x4a2000c003000a0f140008063046d0006001800501ba04dc1e28097202e42ac0004005800607fc0028137078a002c17780091466250c50b8a070306) (ReplayFast.packedGroup 0 0xc0038001038a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30986 : (runProg 6 (evenMask 217) (s30986,get4 s30986 0) p30986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h83 h88 h90 h100 h102 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have good : Claims4 f s30986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u81 81),(R (R Z5519 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2131 u97 97),Z6424,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2920 49),(R Z7197 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4788,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1280,(R (R Z5716 u36 36) u100 100),Z1280,Z1280⟩,⟨(R u12 Z2261 12),Z6620,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3106,Z7643,Z3106,Z3106⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1529,(R Z5963 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z758,Z5324,Z758,Z758⟩,⟨(R u102 Z1901 102),Z6130,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2732 113),(R Z6987 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1090 24),(R (R Z5538 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2164,Z6474,Z2164,Z2164⟩,⟨Z2965,(R Z7237 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4819 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u83 Z1387 83),(R (R Z5769 u36 36) u100 100),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u110 Z2327 110),Z6664,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3122,Z7679,Z3122,Z3122⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5194 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6008,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6864,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z810 u76 76),Z5370,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u102 Z2789 102),(R Z7042 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1174 83),(R (R Z5566 u26 26) u90 90),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R u110 Z2180 110),Z6544,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z3017 u90 90),(R Z7258 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4862 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5786 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6707,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3182,Z7743,Z3182,Z3182⟩⟩,⟨⟨Z676,(R (R Z5224 u26 26) u90 90),Z676,Z676⟩,⟨(R Z1657 u88 88),(R (R Z6036 u70 70) u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 (R u83 Z2633 83) 113),(R (R Z6906 u70 70) u82 82),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u83 (R Z967 u81 81) 83),(R (R Z5418 u26 26) u90 90),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2050,(R Z6204 u82 82),Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z7115,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3596⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4754 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1197 24),(R (R Z5609 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2229,Z6576,Z2229,Z2229⟩,⟨Z3073,(R Z7292 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z455,Z4903,Z455,Z455⟩,⟨Z1491,Z5857,Z1491,Z1491⟩,⟨(R Z2478 u46 46),Z6738,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3218,Z7800,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),Z5267,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z6080 u70 70),Z1808,Z1808⟩,⟨Z2684,(R Z6944 u70 70),Z2684,Z2684⟩,Z3375⟩,⟨⟨(R u83 Z1006 83),(R (R Z5469 u36 36) u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R Z2081 u100 100),(R Z6230 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2878 24),Z7145,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,(R (R Z5524 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨(R u49 Z2930 49),(R Z7216 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4797,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5739,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2274,Z6628,Z2274,Z2274⟩,⟨Z3110,Z7650,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5111 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z5982,Z1536,Z1536⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6824,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z762 15),(R (R Z5332 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1951 102),Z6136,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),(R Z6994 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1094,(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),Z1094,Z1094⟩,⟨(R u110 Z2168 110),Z6488,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z2990 u26 26),(R Z7241 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4823 u26 26) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1401,(R (R Z5773 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,⟨(R u63 Z3128 63),Z7690,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5198 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6019,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6873,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5378 u36 36) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2015,(R Z6184 u82 82),Z2015,Z2015⟩,⟨(R u102 Z2793 102),(R Z7050 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3551⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3868,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1185 24),(R (R Z5571 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z7267 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4867 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5821,Z1447,Z1447⟩,⟨Z2401,(R Z6713 u70 70),Z2401,Z2401⟩,⟨(R Z3200 u46 46),Z7752,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5231 u26 26) u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6054 u70 70),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2647,(R (R Z6910 u70 70) u82 82),Z2647,Z2647⟩,Z3320⟩,⟨⟨(R u24 Z982 24),(R (R Z5423 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2054 u38 38),(R Z6208 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2846 127),Z7119,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4769,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),Z5648,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2238,Z6590,Z2238,Z2238⟩,⟨Z3086,Z7448,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5063 u36 36) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1496,Z5869,Z1496,Z1496⟩,⟨(R u110 Z2493 110),(R Z6751 u82 82),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u110 Z3222 110),Z7825,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5273 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6092 u70 70),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),(R Z6971 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3418⟩,⟨⟨Z1025,Z5497,Z1025,Z1025⟩,⟨Z2095,Z6302,Z2095,Z2095⟩,⟨Z2891,Z7158,Z2891,Z2891⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1080 24),(R (R Z5528 u26 26) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2144,Z6452,Z2144,Z2144⟩,⟨(R u113 Z2946 113),(R Z7227 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4803 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5761 u36 36) u100 100),Z1364,Z1364⟩,⟨(R Z2291 u76 76),Z6642,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3114,Z7662,Z3114,Z3114⟩⟩,⟨⟨(R u12 Z579 12),Z5144,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1546,Z5994,Z1546,Z1546⟩,⟨(R u49 Z2544 49),Z6839,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z767 15),(R (R Z5339 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1956 102),Z6150,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2753,(R Z7017 u70 70),Z2753,Z2753⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2172,Z6500,Z2172,Z2172⟩,⟨Z3003,(R Z7246 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u24 Z367 24),Z4836,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u12 Z1413 12),(R (R Z5777 u36 36) u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u110 Z2380 110),Z6684,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3154 127),Z7725,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5206,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u24 Z1617 24),Z6024,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2595 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u83 Z950 83),Z5400,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2025,(R Z6194 u82 82),Z2025,Z2025⟩,⟨Z2797,Z7081,Z2797,Z2797⟩,Z3572⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3879,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1189 24),(R (R Z5578 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z7275 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z5835,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6720 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z7760,Z3210,Z3210⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z5237 u36 36) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u102 Z1756 102),(R Z6063 u70 70),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2669,(R (R Z6916 u70 70) u82 82),Z2669,Z2669⟩,Z3326⟩,⟨⟨Z986,(R (R Z5427 u26 26) u90 90),Z986,Z986⟩,⟨(R u102 Z2060 102),(R Z6215 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2852 127),Z7125,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4774 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1205 24),Z5693,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2243,Z6595,Z2243,Z2243⟩,⟨Z3094,Z7568,Z3094,Z3094⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5084,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1503,Z5950,Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z6757 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z7836,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5292,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z6099 u70 70),Z1885,Z1885⟩,⟨(R Z2698 u100 100),(R Z6977 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3439⟩,⟨⟨Z1052,(R (R Z5510 u26 26) u90 90),Z1052,Z1052⟩,⟨(R Z2108 u33 33),Z6332,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2902,Z7166,Z2902,Z2902⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R (R Z5534 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2151,Z6464,Z2151,Z2151⟩,⟨(R u113 Z2955 113),(R Z7232 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4814 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u83 Z1375 83),(R (R Z5765 u36 36) u100 100),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3118,Z7671,Z3118,Z3118⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5155 u36 36) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1550,Z6000,Z1550,Z1550⟩,⟨(R u49 Z2548 49),Z6846,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3264⟩,⟨⟨(R u79 Z788 79),Z5360,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6163,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2781,(R Z7030 u70 70),Z2781,Z2781⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3854,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1129,(R (R Z5559 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2176,Z6539,Z2176,Z2176⟩,⟨(R Z3013 u90 90),(R Z7252 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z397,Z4857,Z397,Z397⟩,⟨Z1427,(R (R Z5782 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6702,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3165 127),Z7736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5212 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1648,(R Z6030 u70 70),Z1648,Z1648⟩,⟨(R u113 Z2622 113),(R Z6894 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u83 Z961 83),Z5413,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2030,(R Z6199 u82 82),Z2030,Z2030⟩,⟨Z2806,Z7110,Z2806,Z2806⟩,Z3585⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3885,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 Z1193 24),(R (R Z5585 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2219,Z6568,Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z7285 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4895,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z5848,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6729 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z7768,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u70 70),Z5262,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6068 u70 70),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2673 u36 36),(R Z6937 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3357⟩,⟨⟨Z990,Z5461,Z990,Z990⟩,⟨(R u102 Z2070 102),(R Z6224 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2871,Z7131,Z2871,Z2871⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4783,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5712 u36 36) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u12 Z2252 12),Z6608,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3099,Z7633,Z3099,Z3099⟩⟩,⟨⟨(R Z510 u90 90),Z5099,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1515,Z5958,Z1515,Z1515⟩,⟨(R u49 Z2518 49),(R Z6763 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z753 79),Z5307,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6104 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6983 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3456⟩,⟨⟨Z1063,(R (R Z5515 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2119,Z6348,Z2119,Z2119⟩,⟨(R Z2909 u88 88),(R Z7191 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u81 81),(R (R Z5520 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2133 u97 97),Z6428,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2921 49),(R Z7199 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4789 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5732,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2263 u36 36),Z6623,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3107,Z7645,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5107 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z5964 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6821,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5326,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u102 Z1906 102),Z6132,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),(R Z6989 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1091 24),(R (R Z5539 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2165,Z6476,Z2165,Z2165⟩,⟨Z2977,(R Z7238 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4820 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R (R Z5770 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u110 Z2329 110),Z6667,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3123,Z7680,Z3123,Z3123⟩⟩,⟨⟨Z618,Z5195,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6010,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6866,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z5372,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z2001,(R Z6174 u82 82),Z2001,Z2001⟩,⟨Z2790,(R Z7043 u82 82),Z2790,Z2790⟩,Z3546⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3863,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨(R Z1179 u88 88),(R (R Z5567 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2181 110),Z6548,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u63 Z3024 63),(R Z7260 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4864 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5787 u36 36) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6708,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3188,Z7748,Z3188,Z3188⟩⟩,⟨⟨Z682,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z682,Z682⟩,⟨Z1712,(R Z6042 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3316⟩,⟨⟨(R u83 (R Z969 u81 81) 83),(R (R Z5419 u26 26) u90 90),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6205 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z7116,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4758 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1198 24),(R (R Z5612 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2230,Z6579,Z2230,Z2230⟩,⟨Z3080,Z7427,Z3080,Z3080⟩⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1493,Z5858,Z1493,Z1493⟩,⟨Z2479,Z6741,Z2479,Z2479⟩,⟨(R u110 Z3219 110),Z7801,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5269 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z6084 u70 70),Z1809,Z1809⟩,⟨Z2686,(R Z6945 u70 70),Z2686,Z2686⟩,Z3378⟩,⟨⟨Z1016,(R (R Z5470 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2083,(R Z6231 u82 82),Z2083,Z2083⟩,⟨Z2880,Z7153,Z2880,Z2880⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1077 24),(R (R Z5525 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2138,Z6444,Z2138,Z2138⟩,⟨(R u49 Z2932 49),(R Z7220 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4798,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),Z5740,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2280,Z6632,Z2280,Z2280⟩,⟨Z3111,Z7651,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5112 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1540,Z5984,Z1540,Z1540⟩,⟨Z2541,Z6826,Z2541,Z2541⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5333 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6140,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u113 Z2744 113),(R Z6996 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),Z1095,Z1095⟩,⟨(R u110 Z2169 110),Z6490,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z2992,(R Z7242 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4825 u26 26) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u12 Z1402 12),(R (R Z5774 u36 36) u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2347,Z6679,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7692,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5200,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6020,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6875,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5379 u36 36) u100 100),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2016,(R Z6186 u82 82),Z2016,Z2016⟩,⟨Z2794,(R Z7051 u82 82),Z2794,Z2794⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1186 24),(R (R Z5573 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2191,Z6558,Z2191,Z2191⟩,⟨(R u127 Z3045 127),(R Z7269 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5824,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6714 u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3201 u46 46),Z7753,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5232 u26 26) u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6056 u70 70),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2656,(R (R Z6912 u70 70) u82 82),Z2656,Z2656⟩,Z3321⟩,⟨⟨(R u24 Z983 24),(R (R Z5424 u26 26) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6211 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z7120,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4770 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1202 24),(R (R Z5668 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2240,Z6591,Z2240,Z2240⟩,⟨Z3087,Z7451,Z3087,Z3087⟩⟩,⟨⟨(R Z484 u26 26),Z5073,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1497,Z5874,Z1497,Z1497⟩,⟨(R u110 Z2494 110),(R Z6752 u82 82),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u110 Z3223 110),Z7826,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5274 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6094 u70 70),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2695,(R Z6972 u70 70),Z2695,Z2695⟩,Z3420⟩,⟨⟨(R Z1046 u17 17),Z5504,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2104 u33 33),Z6310,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2896,Z7162,Z2896,Z2896⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5529 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2145,Z6456,Z2145,Z2145⟩,⟨(R u113 Z2947 113),(R Z7228 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1366 u19 19),(R (R Z5762 u36 36) u100 100),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6644,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3115,Z7667,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5152 u36 36) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1547 u90 90),Z5996,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2545 49),Z6841,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z768 15),Z5341,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6152,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2768,(R Z7019 u70 70),Z2768,Z2768⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u110 Z2173 110),Z6524,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3005,(R Z7247 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4849 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u12 Z1414 12),(R (R Z5779 u36 36) u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u110 Z2381 110),Z6686,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3162 127),Z7726,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5207,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,Z6026,Z1629,Z1629⟩,⟨(R u49 Z2596 49),(R Z6889 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u83 Z951 83),Z5405,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2027,(R Z6195 u82 82),Z2027,Z2027⟩,⟨(R u102 Z2798 102),Z7107,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1190 24),(R (R Z5580 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2214,Z6563,Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z7276 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4890,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5840,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6721 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3211 110),Z7761,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z710 110),Z5245,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6064 u70 70),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2670 u36 36),(R Z6934 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3345⟩,⟨⟨(R u24 Z987 24),(R (R Z5428 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2064,(R Z6216 u82 82),Z2064,Z2064⟩,⟨Z2855,Z7126,Z2855,Z2855⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4780,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1207 24),(R (R Z5709 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u12 Z2246 12),Z6599,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3095,Z7573,Z3095,Z3095⟩⟩,⟨⟨(R Z507 u76 76),Z5085,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1504,(R Z5954 u70 70),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6759 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z7846,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5294,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,(R Z6100 u70 70),Z1887,Z1887⟩,⟨(R Z2699 u100 100),(R Z6980 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3451⟩,⟨⟨Z1053,(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),Z1053,Z1053⟩,⟨Z2110,Z6338,Z2110,Z2110⟩,⟨Z2906,Z7170,Z2906,Z2906⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3765,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1087 24),(R (R Z5535 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2152,Z6466,Z2152,Z2152⟩,⟨(R u113 Z2956 113),(R Z7233 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4815 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u83 Z1376 83),(R (R Z5766 u36 36) u100 100),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R Z2318 u46 46),Z6656,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3119,Z7672,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5156 u36 36) u100 100),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R Z1551 u90 90),Z6002,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2549 49),Z6847,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z792 79),Z5361,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6164,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2782 102),(R Z7034 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R Z1155 u19 19),(R (R Z5561 u26 26) u90 90),(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2177,Z6540,Z2177,Z2177⟩,⟨(R Z3014 u90 90),(R Z7254 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4858,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1429,(R (R Z5783 u36 36) u100 100),Z1429,Z1429⟩,⟨(R u110 Z2386 110),Z6703,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3166 127),Z7739,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5219,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z6032 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2623 113),(R Z6899 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u83 (R Z964 u81 81) 83),Z5414,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨Z2038,(R Z6200 u82 82),Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z7111,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4751,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1194 24),(R (R Z5588 u36 36) u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2223,Z6570,Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z7286 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4899,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨Z2454,(R Z6731 u82 82),Z2454,Z2454⟩,⟨(R u110 Z3215 110),Z7771,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z730 15),Z5264,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6070 u70 70),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2678,(R Z6939 u70 70),Z2678,Z2678⟩,Z3359⟩,⟨⟨(R Z994 u19 19),(R (R Z5465 u36 36) u100 100),(R Z994 u19 19),(R Z994 u19 19)⟩,⟨(R u102 Z2071 102),(R Z6226 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u24 Z2872 24),Z7132,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4784,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5713 u36 36) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2254,Z6612,Z2254,Z2254⟩,⟨Z3100,Z7638,Z3100,Z3100⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5102 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1516,Z5959,Z1516,Z1516⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6786,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z754 79),Z5311,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6112,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2719 49),(R Z6984 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3458⟩,⟨⟨Z1064,(R (R Z5516 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2121,Z6412,Z2121,Z2121⟩,⟨(R Z2910 u88 88),(R Z7192 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u81 81),(R (R Z5521 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2134 u97 97),Z6432,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2926 49),(R Z7200 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z271 u38 38),Z4792,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5734,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2269,Z6624,Z2269,Z2269⟩,⟨Z3108,Z7646,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5108 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1534,Z5978,Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6822,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z760 15),(R (R Z5329 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,Z6134,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6990 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1092 24),(R (R Z5540 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2166,Z6482,Z2166,Z2166⟩,⟨Z2986,(R Z7239 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z349,(R (R Z4821 u26 26) u90 90),Z349,Z349⟩,⟨Z1394,(R (R Z5771 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u110 Z2331 110),Z6668,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3124,Z7681,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z5196,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6012,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6868,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5375 u36 36) u100 100),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2002,(R Z6176 u82 82),Z2002,Z2002⟩,⟨(R u102 Z2791 102),(R Z7046 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1183 24),(R (R Z5568 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2182,Z6549,Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R Z7263 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4865 u36 36) u100 100),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1445 u76 76),Z5817,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6711,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3195,Z7749,Z3195,Z3195⟩⟩,⟨⟨Z688,(R (R Z5228 u26 26) u90 90),Z688,Z688⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6044 u70 70),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R (R Z6908 u70 70) u82 82),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3317⟩,⟨⟨Z970,(R (R Z5420 u26 26) u90 90),Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6206 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z7117,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3614⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4766,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1199 24),(R (R Z5613 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,⟨Z3082,Z7429,Z3082,Z3082⟩⟩,⟨⟨(R u12 Z460 12),Z5058,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1494,Z5860,Z1494,Z1494⟩,⟨(R u110 Z2491 110),Z6742,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3220 110),Z7810,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5270 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6090 u70 70),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2688,(R Z6960 u70 70),Z2688,Z2688⟩,Z3380⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z5471 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,(R Z6232 u82 82),Z2084,Z2084⟩,⟨Z2886,Z7155,Z2886,Z2886⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3758,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1078 24),(R (R Z5526 u26 26) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2139,Z6447,Z2139,Z2139⟩,⟨(R u113 Z2940 113),(R Z7224 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4799 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z5747,Z1341,Z1341⟩,⟨(R Z2289 u100 100),Z6634,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3112,Z7655,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5114 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1541,Z5990,Z1541,Z1541⟩,⟨(R u49 Z2542 49),Z6827,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5336 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u102 Z1953 102),Z6144,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2745 113),(R Z6999 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),Z1111,Z1111⟩,⟨Z2170,Z6491,Z2170,Z2170⟩,⟨Z2994,(R Z7243 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u24 Z365 24),Z4827,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u12 Z1404 12),(R (R Z5775 u36 36) u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6680,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3151 127),Z7713,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5204,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6022,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u82 82),Z6876,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u83 Z948 83),(R (R Z5380 u36 36) u100 100),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2022,(R Z6188 u82 82),Z2022,Z2022⟩,⟨(R u102 Z2795 102),(R Z7052 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3559⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3875,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1187 24),(R (R Z5574 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2204,Z6559,Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z7270 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4881,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,Z5826,Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6716 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u46 46),Z7754,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5234 u26 26) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6058 u70 70),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2665,(R (R Z6914 u70 70) u82 82),Z2665,Z2665⟩,Z3322⟩,⟨⟨Z984,(R (R Z5425 u26 26) u90 90),Z984,Z984⟩,⟨(R u102 Z2058 102),(R Z6212 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2849 127),Z7121,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z4772,Z194,Z194⟩,⟨(R u24 Z1203 24),(R (R Z5669 u36 36) u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨Z3091,Z7454,Z3091,Z3091⟩⟩,⟨⟨Z492,(R (R Z5074 u26 26) u90 90),Z492,Z492⟩,⟨Z1499,(R Z5886 u82 82),Z1499,Z1499⟩,⟨(R u110 Z2495 110),(R Z6753 u82 82),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3225,Z7830,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5275 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u97 97),(R Z6095 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2696 u100 100),(R Z6973 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3434⟩,⟨⟨(R Z1048 u17 17),Z5506,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2105 u33 33),Z6314,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2897,Z7164,Z2897,Z2897⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1083,(R (R Z5531 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2146,Z6458,Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z7229 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u83 Z1369 83),(R (R Z5763 u36 36) u100 100),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6646,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3116,Z7668,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5153 u36 36) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1548 u90 90),Z5998,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2546 49),Z6842,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z786 79),(R (R Z5342 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6159,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2776 u38 38),(R Z7020 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u110 Z2174 110),Z6536,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3008,(R Z7248 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u24 Z372 24),Z4855,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1416 u26 26),(R (R Z5780 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6687,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3163 127),Z7731,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5208 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1644,Z6027,Z1644,Z1644⟩,⟨(R u49 Z2597 49),(R Z6890 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u83 Z952 83),Z5409,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2028,(R Z6196 u82 82),Z2028,Z2028⟩,⟨(R u102 Z2799 102),Z7108,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3881,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u24 Z1191 24),(R (R Z5581 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2217,Z6564,Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R Z7277 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z5843,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6724 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3212,Z7762,Z3212,Z3212⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5248 u36 36) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1765,(R Z6066 u70 70),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6935 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3351⟩,⟨⟨(R u24 Z988 24),(R (R Z5430 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2065,(R Z6222 u82 82),Z2065,Z2065⟩,⟨Z2859,Z7127,Z2859,Z2859⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4781,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1208 24),(R (R Z5710 u36 36) u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2248,Z6600,Z2248,Z2248⟩,⟨Z3096,Z7590,Z3096,Z3096⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5088 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1510,(R Z5955 u70 70),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6761 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7847,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5299,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6102 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2700,(R Z6981 u70 70),Z2700,Z2700⟩,Z3452⟩,⟨⟨Z1057,(R (R Z5513 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2112,Z6343,Z2112,Z2112⟩,⟨(R Z2907 u88 88),Z7172,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R u24 Z1088 24),(R (R Z5536 u26 26) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2156,Z6468,Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R Z7235 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u83 Z1381 83),(R (R Z5767 u36 36) u100 100),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R Z2319 u46 46),Z6662,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3120,Z7673,Z3120,Z3120⟩⟩,⟨⟨(R u12 Z588 12),Z5178,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1552 u90 90),Z6004,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2550 49),Z6856,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z793 79),(R (R Z5363 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6166,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2783,(R Z7036 u70 70),Z2783,Z2783⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u83 Z1167 83),(R (R Z5562 u26 26) u90 90),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2178,Z6541,Z2178,Z2178⟩,⟨(R Z3015 u90 90),(R Z7255 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4860 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1438,(R (R Z5784 u36 36) u100 100),Z1438,Z1438⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6704,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3175,Z7740,Z3175,Z3175⟩⟩,⟨⟨Z669,(R (R Z5222 u26 26) u90 90),Z669,Z669⟩,⟨(R Z1654 u88 88),(R (R Z6034 u70 70) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u83 Z2624 83) 113),(R (R Z6902 u70 70) u82 82),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u83 (R Z965 u81 81) 83),Z5415,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2039,(R Z6202 u82 82),Z2039,Z2039⟩,⟨(R u63 Z2815 63),Z7112,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3591⟩⟩,⟨⟨⟨Z173,Z4752,Z173,Z173⟩,⟨(R u24 Z1195 24),(R (R Z5598 u36 36) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2224,Z6571,Z2224,Z2224⟩,⟨Z3068,(R Z7290 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4901,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z5855,Z1482,Z1482⟩,⟨(R Z2476 u46 46),Z6736,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3216,Z7789,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),Z5265,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6072 u70 70),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2680,(R Z6941 u70 70),Z2680,Z2680⟩,Z3372⟩,⟨⟨(R u83 Z1004 83),(R (R Z5466 u36 36) u100 100),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u102 Z2072 102),(R Z6227 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2875 24),Z7135,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4785 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5714 u36 36) u100 100),Z1273,Z1273⟩,⟨(R u12 Z2255 12),Z6618,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3101,Z7640,Z3101,Z3101⟩⟩,⟨⟨Z512,(R (R Z5103 u26 26) u90 90),Z512,Z512⟩,⟨Z1520,Z5960,Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6806,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z755 79),(R (R Z5313 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z6122,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6985 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3460⟩,⟨⟨Z1065,(R (R Z5517 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2125,Z6416,Z2125,Z2125⟩,⟨(R Z2911 u88 88),(R Z7193 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1075 u81 81),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2135 u97 97),Z6438,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2929 49),(R Z7201 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4796,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5738,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2271,Z6627,Z2271,Z2271⟩,⟨Z3109,Z7647,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5109 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1535,Z5980,Z1535,Z1535⟩,⟨(R u113 Z2534 113),Z6823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1923 u97 97),Z6135,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2739 113),(R Z6991 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,(R (R Z5541 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u110 Z2167 110),Z6484,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z2989 u26 26),(R Z7240 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z353,(R (R Z4822 u26 26) u90 90),Z353,Z353⟩,⟨(R u12 Z1400 12),(R (R Z5772 u36 36) u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2338,Z6670,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7685,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5197,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6018,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6872,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z887 u17 17),(R (R Z5376 u36 36) u100 100),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2009,(R Z6182 u82 82),Z2009,Z2009⟩,⟨Z2792,(R Z7048 u82 82),Z2792,Z2792⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1184 24),(R (R Z5569 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2186,Z6551,Z2186,Z2186⟩,⟨(R u63 Z3036 63),(R Z7265 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,(R (R Z4866 u36 36) u100 100),Z406,Z406⟩,⟨(R (R Z1446 u76 76) u90 90),Z5820,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u110 Z2397 110),Z6712,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R Z3198 u46 46),Z7751,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z692,(R (R Z5229 u26 26) u90 90),Z692,Z692⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6052 u70 70),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 (R u83 Z2636 83) 113),(R (R Z6909 u70 70) u82 82),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3318⟩,⟨⟨(R u24 Z981 24),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6207 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z7118,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4768,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1200 24),(R (R Z5614 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,⟨Z3085,Z7446,Z3085,Z3085⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5059 u26 26) u90 90),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1495,Z5864,Z1495,Z1495⟩,⟨(R u110 Z2492 110),Z6747,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3221,Z7824,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5271 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6091 u70 70),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2691,(R Z6969 u70 70),Z2691,Z2691⟩,Z3417⟩,⟨⟨Z1023,Z5495,Z1023,Z1023⟩,⟨Z2089,Z6300,Z2089,Z2089⟩,⟨Z2888,Z7156,Z2888,Z2888⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1079 24),(R (R Z5527 u26 26) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2140,Z6448,Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R Z7225 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4802,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1344,Z5751,Z1344,Z1344⟩,⟨(R (R Z2290 u76 76) u100 100),Z6636,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3113,Z7659,Z3113,Z3113⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5138 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1542,Z5992,Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5337 u26 26) u90 90),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6148,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2750,(R Z7009 u70 70),Z2750,Z2750⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2171,Z6492,Z2171,Z2171⟩,⟨Z3002,(R Z7245 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z366,(R (R Z4828 u36 36) u100 100),Z366,Z366⟩,⟨(R u12 Z1411 12),(R (R Z5776 u36 36) u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6683,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3152 127),Z7724,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5205,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,Z6023,Z1606,Z1606⟩,⟨Z2594,Z6883,Z2594,Z2594⟩,(R u127 Z3291 127)⟩,⟨⟨(R u83 Z949 83),(R (R Z5381 u36 36) u100 100),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2024,(R Z6192 u82 82),Z2024,Z2024⟩,⟨(R u102 Z2796 102),Z7070,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1188 24),(R (R Z5577 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R u127 Z3050 127),(R Z7273 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z5833,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6719 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z7758,Z3208,Z3208⟩⟩,⟨⟨(R u110 Z704 110),Z5236,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u102 Z1755 102),(R Z6062 u70 70),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2668 u36 36),(R (R Z6915 u70 70) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3324⟩,⟨⟨Z985,(R (R Z5426 u26 26) u90 90),Z985,Z985⟩,⟨(R u102 Z2059 102),(R Z6214 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2850 127),Z7123,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),(R (R Z5670 u36 36) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2242,Z6594,Z2242,Z2242⟩,⟨Z3093,Z7482,Z3093,Z3093⟩⟩,⟨⟨Z503,(R (R Z5078 u36 36) u100 100),Z503,Z503⟩,⟨Z1500,Z5918,Z1500,Z1500⟩,⟨Z2505,(R Z6754 u82 82),Z2505,Z2505⟩,⟨(R u63 Z3233 63),Z7831,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5276 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z6096 u70 70),Z1871,Z1871⟩,⟨(R Z2697 u100 100),(R Z6975 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3437⟩,⟨⟨Z1051,(R (R Z5509 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z2107 u33 33),Z6328,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2899,Z7165,Z2899,Z2899⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1085,(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),Z1085,Z1085⟩,⟨Z2150,Z6460,Z2150,Z2150⟩,⟨(R u113 Z2953 113),(R Z7231 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4813 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z5764 u36 36) u100 100),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u100 100),Z6648,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3117,Z7670,Z3117,Z3117⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5154 u36 36) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1549 u90 90),Z5999,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z6843,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z787 79),Z5352,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1962 102),Z6160,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2778 u38 38),(R Z7029 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u110 Z2175 110),Z6538,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3012,(R Z7250 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z386,Z4856,Z386,Z386⟩,⟨Z1425,(R (R Z5781 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6688,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3164 127),Z7734,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5211,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1645,Z6028,Z1645,Z1645⟩,⟨(R u113 Z2621 113),(R Z6891 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u83 Z960 83),Z5412,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2029,(R Z6198 u82 82),Z2029,Z2029⟩,⟨Z2801,Z7109,Z2801,Z2801⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u24 Z1192 24),(R (R Z5583 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2218,Z6567,Z2218,Z2218⟩,⟨(R u127 Z3061 127),(R Z7284 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4892,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z5847,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6726 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3213 110),Z7766,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z5258 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1782,(R Z6067 u70 70),Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R Z6936 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3352⟩,⟨⟨(R u24 Z989 24),(R (R Z5454 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2066,(R Z6223 u82 82),Z2066,Z2066⟩,⟨(R u24 Z2866 24),Z7130,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4782,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,(R (R Z5711 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u12 Z2249 12),Z6604,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3097,Z7592,Z3097,Z3097⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5092 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1514,(R Z5956 u70 70),Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R Z6762 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z7848,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5300,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6103 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6982 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3454⟩,⟨⟨Z1058,(R (R Z5514 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2113,Z6344,Z2113,Z2113⟩,⟨(R Z2908 u88 88),(R Z7190 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1089 24),(R (R Z5537 u26 26) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u110 Z2163 110),Z6472,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z2961,(R Z7236 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4818 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u83 Z1382 83),(R (R Z5768 u36 36) u100 100),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u110 Z2326 110),Z6663,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3121,Z7677,Z3121,Z3121⟩⟩,⟨⟨(R u12 Z590 12),Z5193,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6007,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6858,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z794 79),Z5369,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,Z6167,Z1977,Z1977⟩,⟨Z2788,(R Z7041 u82 82),Z2788,Z2788⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1168 83),(R (R Z5565 u26 26) u90 90),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R u110 Z2179 110),Z6542,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z3016 u90 90),(R Z7256 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4861 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5785 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6706,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3177,Z7741,Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z5223 u26 26) u90 90),Z671,Z671⟩,⟨(R Z1656 u88 88),(R (R Z6035 u70 70) u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u83 (R Z966 u81 81) 83),Z5416,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2040,(R Z6203 u82 82),Z2040,Z2040⟩,⟨(R u63 Z2824 63),Z7113,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3595⟩⟩,⟨⟨⟨Z179,Z4753,Z179,Z179⟩,⟨(R u24 Z1196 24),Z5606,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2225,Z6572,Z2225,Z2225⟩,⟨Z3071,(R Z7291 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4902,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z5856,Z1490,Z1490⟩,⟨(R Z2477 u46 46),Z6737,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3217 110),Z7798,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z734 15),Z5266,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6074 u70 70),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2682,(R Z6943 u70 70),Z2682,Z2682⟩,Z3373⟩,⟨⟨(R u83 Z1005 83),(R (R Z5468 u36 36) u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2076,(R Z6228 u82 82),Z2076,Z2076⟩,⟨(R u24 Z2877 24),Z7136,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R (R Z5715 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u12 Z2258 12),Z6619,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3105,Z7642,Z3105,Z3105⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5104 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1528,(R Z5962 u82 82),Z1528,Z1528⟩,⟨(R u113 Z2526 113),Z6811,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z757 79),Z5316,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),Z6124,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),(R Z6986 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3462⟩,⟨⟨(R Z1070 u81 81),(R (R Z5518 u26 26) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2130 u97 97),Z6420,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2912,(R Z7195 u82 82),Z2912,Z2912⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30986 ok30986)
