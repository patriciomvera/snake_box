import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s21087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 123159127523406) (lf 7046750245) (lf 7046750245)) (node (lf 16711950551) (lf 101166210285606) (lf 16711950551) (lf 16711950551)) (lf 139105067245805)) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416491669) (lf 1004403881369075724) (lf 12416491669) (lf 12416491669)) (node (lf 1827023) (lf 129757136912476) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 10537345173) (lf 9150404799263056248856) (lf 10537345173) (lf 10537345173)) (node (lf 16980123821) (lf 14966931530) (lf 16980123821) (lf 16980123821)) (lf 16040960235) (lf 3293509)) (node (node (lf 221199) (lf 9298023798844391161900) (lf 221199) (lf 221199)) (node (lf 1071978770998050958) (lf 1098993765584617535) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 1597575) (lf 878304193461829676) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (node (lf 67626206978123) (lf 11409358890) (lf 67626206978123) (lf 67626206978123)) (lf 1007711)) (node (node (lf 774704907479523466) (lf 1008922877850550356) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135801968418983) (lf 1004413777510744084) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 1098989367538090058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841)) (node (node (lf 14429905047) (lf 8855392002071987912728) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047669792) (lf 122607492448306) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 139104396091627) (lf 3195219)) (node (node (lf 1826967) (lf 8855446056262632734764) (lf 1826967) (lf 1826967)) (node (lf 102158438020455122562727954) (lf 120955675049996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114405) (lf 138549404860483))) (node (node (node (lf 1351813) (lf 12215148598) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594852366) (lf 8265123242996786741326) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555817045) (lf 12348686392) (lf 53332555817045) (lf 53332555817045)) (lf 9445859000902036996286)) (node (node (lf 13892706439) (lf 94567664025616) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 909817291058266148) (lf 66524816023577) (lf 66524816023577)) (lf 8929278100447367282850) (lf 3309867)) (node (node (lf 3959660571) (lf 105563585773596) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 122609640030276) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7449960527) (lf 3473761)) (node (node (lf 15100813469) (lf 9150539923744552026166) (lf 15100813469) (lf 15100813469)) (node (lf 51132995624981) (lf 115458653700116) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943) (lf 981891930814890000))) (node (node (node (lf 1253509) (lf 12885426211) (lf 1253509) (lf 1253509)) (node (lf 12282388627) (lf 8855446081551400173658) (lf 12282388627) (lf 12282388627)) (node (lf 139103322218653) (lf 852038) (lf 139103322218653) (lf 139103322218653)) (lf 17249018097)) (node (node (lf 14161191059) (lf 6346382606463792283672) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 14966669354) (lf 12550758555) (lf 12550758555)) (lf 1892455) (lf 3359035)) (node (node (lf 10478164982626875817996) (lf 95669054717996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 981897982089117834) (lf 134155384815686) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129722695761) (lf 3408241)) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (node (lf 16443416725) (lf 97867541135396) (lf 16443416725) (lf 16443416725)) (lf 1153058410315284664) (lf 963877532842246168)))) (node (node (node (node (lf 90119) (lf 963877533110681628) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711868569) (lf 11140726822) (lf 16711868569) (lf 16711868569)) (lf 17249050861)) (node (node (lf 24740957921293) (lf 16644333688) (lf 24740957921293) (lf 24740957921293)) (node (lf 2007189) (lf 1004418175020449804) (lf 2007189) (lf 2007189)) (node (lf 12987084341976450695200) (lf 134156257230956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408145)) (node (node (lf 1237015) (lf 9150449835259330035736) (lf 1237015) (lf 1237015)) (node (lf 2072733) (lf 14966997074) (lf 2072733) (lf 2072733)) (lf 16040943819) (lf 3227975)) (node (node (lf 778255) (lf 119858310889516) (lf 778255) (lf 778255)) (node (lf 62127843434513) (lf 1099000919389798492) (lf 62127843434513) (lf 62127843434513)) (lf 9224480056519836713138) (lf 3539325))) (node (node (node (lf 1335443) (lf 927836092177694764) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 136354475212896) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825607806998102042) (lf 909820590197129258) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105591)) (node (node (lf 3154255887) (lf 1080981571400237142) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 1062930883168428052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 1098993765584617552) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 10330428900450345598996) (lf 9150593950447406153752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526433) (lf 1062972119552196658) (lf 12953526433) (lf 12953526433)) (lf 132507057823917) (lf 3408215)) (node (node (lf 2214830105) (lf 105564793733166) (lf 2214830105) (lf 2214830105)) (node (lf 133604958691475) (lf 76972793839628) (lf 133604958691475) (lf 133604958691475)) (lf 9298276040563618513108) (lf 774708755769425936))) (node (node (node (lf 2617368583) (lf 981884785264377910) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 9150666037728258162766) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398294557) (lf 129754720993336) (lf 51133398294557) (lf 51133398294557)) (lf 8658067553)) (node (node (lf 1224996691971784716) (lf 113259361976336) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622839) (lf 1004418176631062564) (lf 16711622839) (lf 16711622839)) (lf 7047258181) (lf 3457327)) (node (node (lf 10537361547) (lf 117658213859356) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 129757338239044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175194347) (lf 3162467)) (node (node (lf 15100813457) (lf 8855446061760190873654) (lf 15100813457) (lf 15100813457)) (node (lf 64327672045637) (lf 134150351650836) (lf 64327672045637) (lf 64327672045637)) (lf 66528440393833) (lf 1134996725959720976))) (node (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 12416606373) (lf 122605479125012) (lf 12416606373) (lf 12416606373)) (node (lf 9298167940976811344028) (lf 13556842570) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17248952513)) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 14161240211) (lf 14161240211)) (node (lf 12953542829) (lf 1004423674591936554) (lf 12953542829) (lf 12953542829)) (lf 16040911015) (lf 3350935)) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695823) (lf 990902975072010314) (lf 1695823) (lf 1695823)) (lf 13577380161132323209296) (lf 3539313)) (node (node (lf 15369347237) (lf 8265069192104676802624) (lf 15369347237) (lf 15369347237)) (node (lf 65426781003847) (lf 111061680865316) (lf 65426781003847) (lf 65426781003847)) (lf 8255266907) (lf 1116999920173121560)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 96218878664843) (lf 136353669906516) (lf 96218878664843) (lf 96218878664843)) (node (lf 16711852185) (lf 129753513033766) (lf 16711852185) (lf 16711852185)) (lf 16980549853)) (node (node (lf 86321394720907) (lf 963883583041880142) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633159703) (lf 12819005460) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821409) (lf 134148203872324) (lf 17248821409) (lf 17248821409)) (lf 3178773)) (node (node (lf 5838675991) (lf 119856968712216) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 852031) (lf 516155) (lf 516155)) (lf 9224444023324234301610) (lf 3244363)) (node (node (lf 1319055) (lf 138550008840236) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 6789140486433576091660) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727597867093) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1135001675037114412) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (node (lf 138003542139035) (lf 111062620389426) (lf 138003542139035) (lf 138003542139035)) (lf 2056439)) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 11006369828) (lf 4362543159) (lf 4362543159)) (lf 1892547) (lf 3490079)) (node (node (lf 12416393367) (lf 6715389547731715719196) (lf 12416393367) (lf 12416393367)) (node (lf 565315) (lf 1004413779926663224) (lf 565315) (lf 565315)) (lf 9298240007368016167084) (lf 3359067)) (node (node (lf 2214797329) (lf 8855274924974350483510) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056162730178) (lf 90169885884436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8121147447) (lf 837759150552727568))) (node (node (node (lf 1171591) (lf 864793393975787578) (lf 1171591) (lf 1171591)) (node (lf 1071961176664260750) (lf 8855446078252865290324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057693) (lf 655428) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753)) (node (node (lf 10805715085) (lf 136349106503696) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 1099000915631702052) (lf 16711688377) (lf 16711688377)) (lf 7315693605) (lf 3277107)) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 14965932102) (lf 1663051) (lf 1663051)) (lf 16040943823) (lf 3342691)) (node (node (lf 303139) (lf 123157785346106) (lf 303139) (lf 303139)) (node (lf 14832804051) (lf 945837291111759892) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259515448) (lf 878297595049787416))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (node (lf 1466517) (lf 14965932095) (lf 1466517) (lf 1466517)) (node (lf 1826911) (lf 14764703824) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 15944596496403) (lf 94568200896536) (lf 15944596496403) (lf 15944596496403)) (node (lf 1532061) (lf 12819300408) (lf 1532061) (lf 1532061)) (lf 8121032807) (lf 3473729)) (node (node (lf 121506572181645) (lf 7822257251347178405932) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535523106831) (lf 1099000918181838922) (lf 44535523106831) (lf 44535523106831)) (lf 140753663541484) (lf 3252619)) (node (node (lf 6912598055) (lf 8043744292016778559552) (lf 6912598055) (lf 6912598055)) (node (lf 12618104422856248672278) (lf 11006705700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099) (lf 878296495806578716)))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810658) (lf 131955757547606) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1117015867253227672) (lf 101166478721066) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1056879)) (node (node (lf 95118293082253) (lf 1080977167783411747) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 122605479165972) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 129749620686916) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 10268893319) (lf 138548666662936) (lf 10268893319) (lf 10268893319)) (node (lf 1564859) (lf 15839518828) (lf 1564859) (lf 1564859)) (lf 13429734148749317144620) (lf 3211601)) (node (node (lf 1269903) (lf 8265096202707324796972) (lf 1269903) (lf 1269903)) (node (lf 63228026216531) (lf 97865930522636) (lf 63228026216531) (lf 63228026216531)) (lf 13724936103172250566740) (lf 94568939282476))) (node (node (node (lf 4630683653) (lf 1008913530592428078) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9150539936938691559502) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029675162) (lf 129754318340146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023647)) (node (node (lf 13892722831) (lf 1080987068958376032) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 1004400584444756004) (lf 8120639543) (lf 8120639543)) (lf 1925283) (lf 3260709)) (node (node (lf 12416458905) (lf 7895981168451274506268) (lf 12416458905) (lf 12416458905)) (node (lf 1663171) (lf 6375915588) (lf 1663171) (lf 1663171)) (lf 1135039063399366828) (lf 3318163)) (node (node (lf 6509830161) (lf 116560447045686) (lf 6509830161) (lf 6509830161)) (node (lf 8929206034056095482002) (lf 9932668948) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130791) (lf 927831143100301328))) (node (node (node (lf 11208417415) (lf 981891933633462330) (lf 11208417415) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 8265123247394833252438) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709890977949) (lf 15838576708) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873)) (node (node (lf 5570207763) (lf 8855391997673941401616) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 122606687141926) (lf 1531963) (lf 1531963)) (lf 16443613413) (lf 3424567)) (node (node (lf 51129505521685) (lf 8043735265026314502172) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175328513094792527882) (lf 122610311200838) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040714415) (lf 3244397)) (node (node (lf 1351843) (lf 116561118134336) (lf 1351843) (lf 1351843)) (node (lf 121510330785941) (lf 9002956945263654748180) (lf 121510330785941) (lf 121510330785941)) (lf 16712130745) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 1004392886252634124) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 14093713490) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 10182981046451145187346) (lf 7084369463003828371480) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1581229) (lf 1826884) (lf 1581229) (lf 1581229)) (lf 7315742795) (lf 3178821)) (node (node (lf 270363) (lf 7822284272944942678060) (lf 270363) (lf 270363)) (node (lf 100949364644900102929465358) (lf 1004423677276291154) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679251) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 9298167925027583557696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553951382) (lf 1062939679261229092) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109) (lf 837759151358033948))))) (node (node (node (node (node (lf 90117) (lf 927831143905607708) (lf 90117) (lf 90117)) (node (lf 7046897703) (lf 131955220676686) (lf 7046897703) (lf 7046897703)) (node (lf 15101255833) (lf 11140628518) (lf 15101255833) (lf 15101255833)) (lf 16980599021)) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 16443187365) (lf 122604942295052) (lf 16443187365) (lf 16443187365)) (node (lf 1843297) (lf 134155183489116) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 14295441557) (lf 105563317338136) (lf 14295441557) (lf 14295441557)) (node (lf 16980123805) (lf 655423) (lf 16980123805) (lf 16980123805)) (lf 16846266603) (lf 3342661)) (node (node (lf 778267) (lf 113261241024556) (lf 778267) (lf 778267)) (node (lf 130856783569038) (lf 1099000918718709842) (lf 130856783569038) (lf 130856783569038)) (lf 16443662547) (lf 3375485))) (node (node (node (lf 1204363) (lf 864785697394393132) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398212635) (lf 129753781469226) (lf 51133398212635) (lf 51133398212635)) (lf 974943)) (node (node (lf 774704907278172292) (lf 1080980471888609364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968418967) (lf 122605479264276) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 8117513259410799607882) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 8043744270026546003992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253865320504) (lf 1004413779524010034) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 132507057873069) (lf 3277139)) (node (node (lf 1564815) (lf 9150593961442522431532) (lf 1564815) (lf 1564815)) (node (lf 120410953392339) (lf 9396092940) (lf 120410953392339) (lf 120410953392339)) (lf 16712114389) (lf 878285499884830736))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 8855446074954330406990) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 115461069619256) (lf 68725987057755) (lf 68725987057755)) (lf 2105473)) (node (node (lf 13892968591) (lf 8855211853688846254096) (lf 13892968591) (lf 13892968591)) (node (lf 8120639513) (lf 1004413778584485924) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 3359023)) (node (node (lf 6107144219) (lf 8265006121918684200988) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 120952655151172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960495) (lf 3490145)) (node (node (lf 12953329817) (lf 8043744286519220420662) (lf 12953329817) (lf 12953329817)) (node (lf 64327135158341) (lf 120956211920916) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871) (lf 1008895936393117712))) (node (node (node (lf 1253521) (lf 12886237248) (lf 1253521) (lf 1253521)) (node (lf 16308953267) (lf 9150593986731289870426) (lf 16308953267) (lf 16308953267)) (node (lf 139103053717661) (lf 15838576710) (lf 139103053717661) (lf 139103053717661)) (lf 17249018081)) (node (node (lf 12013723795) (lf 7084252369413516525592) (lf 12013723795) (lf 12013723795)) (node (lf 16845856939) (lf 1004403883382341674) (lf 16845856939) (lf 16845856939)) (lf 7047274567) (lf 3391803)) (node (node (lf 86322065875085) (lf 7822203208151649861676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 122609103142986) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 70926084186193) (lf 3457393)) (node (node (lf 3020201989) (lf 136352327729216) (lf 3020201989) (lf 3020201989)) (node (lf 134705007206549) (lf 101166076067876) (lf 134705007206549) (lf 134705007206549)) (lf 2056315) (lf 981891931351760920)))) (node (node (node (node (lf 155655) (lf 981874339434151964) (lf 155655) (lf 155655)) (node (lf 58827026571307) (lf 119860995244116) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843413) (lf 115459861659686) (lf 1843413) (lf 1843413)) (lf 17249050845)) (node (node (lf 9887580933094851559428) (lf 16644595832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443023509) (lf 1062926485121916940) (lf 16443023509) (lf 16443023509)) (node (lf 106390194929471084095471648) (lf 134148203790404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457297)) (node (node (lf 1677910035) (lf 113259898847256) (lf 1677910035) (lf 1677910035)) (node (lf 16979959965) (lf 14764703807) (lf 16979959965) (lf 16979959965)) (lf 16040943787) (lf 3260743)) (node (node (lf 86441664369572614215221262) (lf 123156845821996) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 1099008066416705644) (lf 62128917192721) (lf 62128917192721)) (lf 2007157) (lf 3359103))) (node (node (node (lf 1597587) (lf 981879287706239020) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 138553498501216) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510733439179) (lf 101167015591986) (lf 121510733439179) (lf 121510733439179)) (lf 2105583)) (node (node (lf 5301739535) (lf 1008926174237950042) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 1062972117538930708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 9003002015344788996178) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 1261038683667218452) (lf 9298167903037351002136) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 17248559289) (lf 1099000916571226162) (lf 17248559289) (lf 17248559289)) (lf 139104396091565) (lf 3424599)) (node (node (lf 2214830097) (lf 113261375242286) (lf 2214830097) (lf 2214830097)) (node (lf 133605361377491) (lf 909804097522712588) (lf 133605361377491) (lf 133605361377491)) (lf 2023543) (lf 878297594512916496))) (node (node (node (lf 4764852231) (lf 1008913531129298998) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 8043744303011894837332) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 134152767569976) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521)) (node (node (lf 10035389081661512728588) (lf 116557896908816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 106115288719513) (lf 990882084351082532) (lf 106115288719513) (lf 106115288719513)) (lf 7047258149) (lf 3506479)) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 12027664488512300269574) (lf 134155384815684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175194343) (lf 3228003)) (node (node (lf 15101075617) (lf 9298239977124063477814) (lf 15101075617) (lf 15101075617)) (node (lf 51132995510293) (lf 945837291111743508) (lf 51132995510293) (lf 51132995510293)) (lf 70926621122665) (lf 878287699444989976))) (node (node (node (lf 5033271307) (lf 981890282822516800) (lf 5033271307) (lf 5033271307)) (node (lf 12416606357) (lf 122606552866852) (lf 12416606357) (lf 12416606357)) (node (lf 1135030266232520860) (lf 129755928952906) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17248821441)) (node (node (lf 14161436819) (lf 9297861658262689251352) (lf 14161436819) (lf 14161436819)) (node (lf 12953542813) (lf 1062972119015325738) (lf 12953542813) (lf 12953542813)) (lf 16577781927) (lf 3375425)) (node (node (lf 10805813389) (lf 7822239236948668891180) (lf 10805813389) (lf 10805813389)) (node (lf 44535523139655) (lf 1004423676739420234) (lf 44535523139655) (lf 44535523139655)) (lf 140753663541484) (lf 3178869)) (node (node (lf 1026915284114751620) (lf 8265096213702441074752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834326425623) (lf 11006509092) (lf 47834326425623) (lf 47834326425623)) (lf 8255135803) (lf 1134996726496591896)))) (node (node (node (node (lf 1138821) (lf 1080971123422527516) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 138552693194836) (lf 102816082649227) (lf 102816082649227)) (node (lf 2040033) (lf 134151559610406) (lf 2040033) (lf 2040033)) (lf 16980484317)) (node (node (lf 95117487743115) (lf 981897981551394894) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407757334) (lf 9932890132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564941984) (lf 990907372917112900) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)) (node (node (lf 5838659603) (lf 123155503644696) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 1564776) (lf 516151) (lf 516151)) (lf 1941613) (lf 3293515)) (node (node (lf 1564833) (lf 7822347323339725979692) (lf 1564833) (lf 1564833)) (node (lf 1513271053890756624) (lf 91268860657676) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 112434676557187077582389332) (lf 3539327))) (node (node (node (lf 2483134469) (lf 878304193596047406) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 7896161339924160348238) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003407855819) (lf 11946033202) (lf 138003407855819) (lf 138003407855819)) (lf 2056431)) (node (node (lf 9731956875) (lf 1135026963804553306) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 12819136548) (lf 35737953558553) (lf 35737953558553)) (lf 1892515) (lf 3522847)) (node (node (lf 1253527) (lf 7084324429206577840156) (lf 1253527) (lf 1253527)) (node (lf 581699) (lf 1004418177973239864) (lf 581699) (lf 581699)) (lf 1080994218402152620) (lf 3391835)) (node (node (lf 4362346521) (lf 105565330604086) (lf 4362346521) (lf 4362346521)) (node (lf 8043744303020015894674) (lf 91269397528596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798647) (lf 864780748316999696))) (node (node (node (lf 1237127) (lf 12483584058) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 9150593983432754987092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 14093533252) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249)) (node (node (lf 87970662170764) (lf 7822347307946563190800) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711622809) (lf 11140587558) (lf 16711622809) (lf 16711622809)) (lf 7852564549) (lf 3309875)) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 115455096930374) (lf 58829979639883) (lf 58829979639883)) (lf 16040943791) (lf 3211625)) (node (node (lf 319523) (lf 8265123232001670463546) (lf 319523) (lf 319523)) (node (lf 16443416787) (lf 7748542319452104507412) (lf 16443416787) (lf 16443416787)) (lf 13872528070710259417144) (lf 878301993096364056))) (node (node (node (lf 10403029131) (lf 13826023502) (lf 10403029131) (lf 10403029131)) (node (lf 2007219) (lf 122609640030271) (lf 2007219) (lf 2007219)) (node (lf 794719) (lf 852048) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 15944596496389) (lf 7822194189957278826520) (lf 15944596496389) (lf 15944596496389)) (node (lf 2072763) (lf 14966784056) (lf 2072763) (lf 2072763)) (lf 8121098345) (lf 3506497)) (node (node (lf 14832345237) (lf 8264979109117012951084) (lf 14832345237) (lf 14832345237)) (node (lf 61028197556295) (lf 122609640030288) (lf 61028197556295) (lf 61028197556295)) (lf 17181843694) (lf 3375481)) (node (node (lf 100617059360903) (lf 8265123235300205346880) (lf 100617059360903) (lf 100617059360903)) (node (lf 12618104422856248573974) (lf 129753378816036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701) (lf 878297595318222876)))) (node (node (node (node (lf 1138823) (lf 1135014318951071772) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 136353804124246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794139) (lf 11409063978) (lf 1794139) (lf 1794139)) (lf 1056863)) (node (node (lf 6346382602072256233604) (lf 1080977171206242382) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 81370236370964) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 134148203872326) (lf 942183) (lf 942183)) (lf 3408153)) (node (node (lf 12282175639) (lf 7896134288639582126104) (lf 12282175639) (lf 12282175639)) (node (lf 1564855) (lf 16375513183) (lf 1564855) (lf 1564855)) (lf 13429788193594314407980) (lf 3244369)) (node (node (lf 1564827) (lf 8855392013067104190508) (lf 1564827) (lf 1564827)) (node (lf 50033618214931) (lf 101164465455116) (lf 50033618214931) (lf 50033618214931)) (lf 16712114419) (lf 102265520676922))) (node (node (node (lf 4630814725) (lf 1080971124630487086) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 8043744299713359953998) (lf 15906218125) (lf 15906218125)) (node (lf 9224371956933029609626) (lf 12348588088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023615)) (node (node (lf 11745222795) (lf 1135030262339436640) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 122606552907812) (lf 66524279136281) (lf 66524279136281)) (lf 1990851) (lf 3309861)) (node (node (lf 1319065) (lf 8264916049926136627228) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 14965850180) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 3375457)) (node (node (lf 6510092321) (lf 117659958689846) (lf 6510092321) (lf 6510092321)) (node (lf 1744981) (lf 9932685332) (lf 1744981) (lf 1744981)) (lf 16712130775) (lf 954870333050617872))) (node (node (node (lf 1187975) (lf 1008908582051905594) (lf 1187975) (lf 1187975)) (node (lf 11289920813158002606098) (lf 8855419057754612645974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766869) (lf 16375513156) (lf 139103053766869) (lf 139103053766869)) (lf 17249050865)) (node (node (lf 5570453523) (lf 9150539902853831098384) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909018) (lf 1004418176765280294) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15906676901) (lf 3473719)) (node (node (lf 51129237020685) (lf 8855392004271011168284) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 6980100166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8855513644349823500462) (lf 3260781)) (node (node (lf 1368227) (lf 117660629778496) (lf 1368227) (lf 1368227)) (node (lf 134704470319253) (lf 9003001981259928535060) (lf 134704470319253) (lf 134704470319253)) (lf 17249018101) (lf 13087473688))) (node (node (node (lf 11476885643) (lf 14362894422) (lf 11476885643) (lf 11476885643)) (node (lf 1515685) (lf 12818939916) (lf 1515685) (lf 1515685)) (node (lf 1843423) (lf 129756465823826) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581213) (lf 778310) (lf 1581213) (lf 1581213)) (lf 7315742763) (lf 3195205)) (node (node (lf 270359) (lf 8265006130714777223212) (lf 270359) (lf 270359)) (node (lf 131405532717199) (lf 115455701016658) (lf 131405532717199) (lf 131405532717199)) (lf 7852679219) (lf 3506553)) (node (node (lf 1035923583015338118) (lf 9150666030031676768320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101255893) (lf 1062939679261524004) (lf 15101255893) (lf 15101255893)) (lf 114852675792889672658419804) (lf 878304192388087836))))) (node (node (node (node (node (lf 155653) (lf 927848736091652124) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 136353267253326) (lf 7046897701) (lf 7046897701)) (node (lf 2040023) (lf 11140644902) (lf 2040023) (lf 2040023)) (lf 16980599005)) (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351829) (lf 76972189859852) (lf 1351829) (lf 1351829)) (node (lf 53332555735073) (lf 15838576744) (lf 53332555735073) (lf 53332555735073)) (lf 3326221)) (node (node (lf 14295474325) (lf 8265006119719660945432) (lf 14295474325) (lf 14295474325)) (node (lf 1417373) (lf 778320) (lf 1417373) (lf 1417373)) (lf 15906726091) (lf 3162439)) (node (node (lf 188431) (lf 116559775957036) (lf 188431) (lf 188431)) (node (lf 62128917192783) (lf 120953259155548) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515) (lf 3391869))) (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 138553095848026) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961242) (lf 134151828045866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 774704907479523460) (lf 981902379597906006) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7010591510958326464662) (lf 1004418175557320724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 9002956974950468698186) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705568800) (lf 122607492530226) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104127639725) (lf 3342675)) (node (node (lf 1826959) (lf 9298167914032467279916) (lf 1826959) (lf 1826959)) (node (lf 118211795902611) (lf 129751768203276) (lf 118211795902611) (lf 118211795902611)) (lf 16980549861) (lf 734172510832263184))) (node (node (node (lf 11074117765) (lf 927848737836482614) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 9150593980134220103758) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555816989) (lf 120958627840056) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577)) (node (node (lf 7600842263877932630150) (lf 105562780467216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526455) (lf 122606553006116) (lf 12953526455) (lf 12953526455)) (lf 7315726437) (lf 3408175)) (node (node (lf 6107389979) (lf 113260167282716) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 122610311200836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449927727) (lf 3514795)) (node (node (lf 15100813465) (lf 8265105215404137693238) (lf 15100813465) (lf 15100813465)) (node (lf 46734814781461) (lf 9932963860) (lf 46734814781461) (lf 46734814781461)) (lf 9150697582724241866934) (lf 1008913528579162128))) (node (node (node (lf 83572548485252) (lf 12885450816) (lf 83572548485252) (lf 83572548485252)) (node (lf 8929061901273685835922) (lf 9298167939321234718810) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232520916) (lf 16375513158) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249018049)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 122606955561002) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047274535) (lf 3473723)) (node (node (lf 10537361549) (lf 8264925065921484406828) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173196812426) (lf 945866978798223434) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13577380161132323242088) (lf 3482023)) (node (node (lf 6778363941) (lf 138551351017536) (lf 6778363941) (lf 6778363941)) (node (lf 1098999269653364884) (lf 11006410788) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389615707) (lf 1008913529116033048)))) (node (node (node (node (lf 155659) (lf 981891931620196380) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 123159530176596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2040021) (lf 120957419880486) (lf 2040021) (lf 2040021)) (lf 139104664527069)) (node (node (lf 9887652990688889487364) (lf 16912769148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098979476094877844) (lf 1099000914021089292) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12987084341976450596896) (lf 990902974870536260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3490065)) (node (node (lf 1677910023) (lf 116558433779736) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671697289372) (lf 14765514844) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16846250155) (lf 3162443)) (node (node (lf 1319067) (lf 131952938975276) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 81373255860236) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 68727597867123) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1008900885470511148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 136355548954736) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510733439131) (lf 11945934898) (lf 121510733439131) (lf 121510733439131)) (lf 2105567)) (node (node (lf 5301723147) (lf 1008926176385433690) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 1099000914557960212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925351) (lf 3408159)) (node (node (lf 1261038684137005078) (lf 9150666008041444212760) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1153027620231119008) (lf 122607895085112) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 139104127590573) (lf 3490135)) (node (node (lf 4362346525) (lf 123156980039726) (lf 4362346525) (lf 4362346525)) (node (lf 133605092909203) (lf 76972793921548) (lf 133605092909203) (lf 133605092909203)) (lf 8121147507) (lf 819744752043212816))) (node (node (node (lf 4764917767) (lf 1080971125167358006) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 8855401042256591503444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 573508) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801)) (node (node (lf 1225023081257508878) (lf 123154966773776) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 136902151184567) (lf 1004423674189283364) (lf 136902151184567) (lf 136902151184567)) (lf 7852630117) (lf 3522863)) (node (node (lf 14698127515) (lf 123155772080156) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 111057050353734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194319) (lf 3260771)) (node (node (lf 8265006124671490523280) (lf 105565599039546) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 64327672045589) (lf 990873288056537108) (lf 64327672045589) (lf 64327672045589)) (lf 66528306077753) (lf 774708756306296856))) (node (node (node (lf 2885804043) (lf 1116999922857476160) (lf 2885804043) (lf 2885804043)) (node (lf 16443187379) (lf 1826879) (lf 16443187379) (lf 16443187379)) (node (lf 1135028616763703452) (lf 134153975529546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9482761497348356702400)) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123835) (lf 1099000916034355242) (lf 16980123835) (lf 16980123835)) (lf 135255904018598) (lf 3408193)) (node (node (lf 121506840682637) (lf 7896026213243641315372) (lf 121506840682637) (lf 121506840682637)) (node (lf 61028331806795) (lf 1062960569982378058) (lf 61028331806795) (lf 61028331806795)) (lf 140753663541484) (lf 3277173)) (node (node (lf 1368103) (lf 8855392024062220468288) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672326) (lf 115459727441956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16980599003) (lf 1135014318682636312)))) (node (node (node (node (lf 1204357) (lf 1116982328255512604) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 119861129461846) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843353) (lf 91264834388006) (lf 1843353) (lf 1843353)) (lf 9445872513900345131228)) (node (node (lf 86321394720901) (lf 1008919577168183374) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 14966489108) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1098993765584617540) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 5838921751) (lf 131951596797976) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 852063) (lf 516143) (lf 516143)) (lf 68727060930605) (lf 3490127)) (node (node (lf 1826977) (lf 8265069181109560524844) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 747674510937079820) (lf 1728595) (lf 1728595)) (lf 13724918087124272316500) (lf 107212047671312))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 8265096221399022469198) (lf 11611185293) (lf 11611185293)) (node (lf 9224371956933029675210) (lf 120958225186866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415)) (node (node (lf 9731956871) (lf 1135026965952036954) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 11006631972) (lf 66524816023607) (lf 66524816023607)) (lf 1990891) (lf 3178789)) (node (node (lf 1253525) (lf 94568469331996) (lf 1253525) (lf 1253525)) (node (lf 614467) (lf 1062950674377728056) (lf 614467) (lf 614467)) (lf 1135039063399415980) (lf 3490139)) (node (node (lf 6509830169) (lf 7822284278442500816950) (lf 6509830169) (lf 6509830169)) (node (lf 8929188018558074372242) (lf 93468420816916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986667575) (lf 10939924496))) (node (node (node (lf 1368199) (lf 13087752250) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 9150666041026793046100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890978005) (lf 14764703812) (lf 123709890978005) (lf 123709890978005)) (lf 8657969217)) (node (node (lf 1204243) (lf 9150512881256066826256) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 12819152934) (lf 136902151184537) (lf 136902151184537)) (lf 7852564517) (lf 3326259)) (node (node (lf 1286173) (lf 7896134290838605381660) (lf 1286173) (lf 1286173)) (node (lf 12175328519692063694914) (lf 122609640030278) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16040911055) (lf 3309929)) (node (node (lf 352291) (lf 8855446063959214129210) (lf 352291) (lf 352291)) (node (lf 14295916693) (lf 945837291111841812) (lf 14295916693) (lf 14295916693)) (lf 16712130805) (lf 837759151089598488))) (node (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 12013838485) (lf 1004384090159480844) (lf 12013838485) (lf 12013838485)) (node (lf 778331) (lf 15838576720) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980074669) (lf 1564740) (lf 16980074669) (lf 16980074669)) (lf 13282196226605860044900) (lf 3522881)) (node (node (lf 14832345229) (lf 105564659515436) (lf 14832345229) (lf 14832345229)) (node (lf 43435743043599) (lf 134148203872319) (lf 43435743043599) (lf 43435743043599)) (lf 17181843692) (lf 3408249)) (node (node (lf 127005875364007) (lf 8855446067257749012544) (lf 127005875364007) (lf 127005875364007)) (node (lf 16577650899) (lf 134151425392676) (lf 16577650899) (lf 16577650899)) (lf 68727732019293) (lf 819744752848519196)))) (node (node (node (node (lf 1204359) (lf 819749701120606252) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 138552827412566) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398278219) (lf 11409162282) (lf 51133398278219) (lf 51133398278219)) (lf 1007735)) (node (node (lf 702640716170477700) (lf 1135020368882270286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 122605479182356) (lf 135802102669463) (lf 135802102669463)) (node (lf 942187) (lf 1098993765584617542) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 12282159251) (lf 8265069170114444247064) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 16376389748) (lf 1564847) (lf 1564847)) (lf 13429788191944845590572) (lf 3342673)) (node (node (lf 1826971) (lf 9298113870836938735660) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222141603906) (lf 9395798028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980549875) (lf 105564055560256))) (node (node (node (lf 1155205) (lf 837769597188259894) (lf 1155205) (lf 1155205)) (node (lf 1062944631225090188) (lf 8265105228598277226574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956382669815962) (lf 12348604472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958111)) (node (node (lf 13892706443) (lf 1135030264486920288) (lf 13892706443) (lf 13892706443)) (node (lf 4362543129) (lf 90166329393188) (lf 4362543129) (lf 4362543129)) (lf 1990819) (lf 3326245)) (node (node (lf 1515673) (lf 8855256896282189807644) (lf 1515673) (lf 1515673)) (node (lf 1459221260487139394) (lf 122609103093828) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7584211023) (lf 3408225)) (node (node (lf 10805813401) (lf 123157516910646) (lf 10805813401) (lf 10805813401)) (node (lf 51132995625029) (lf 111060607123476) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743) (lf 963877532305375248))) (node (node (node (lf 1253511) (lf 1135009371618508858) (lf 1253511) (lf 1253511)) (node (lf 11289920815357025861650) (lf 9150566962934502342742) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766813) (lf 655430) (lf 139103053766813) (lf 139103053766813)) (lf 17249050849)) (node (node (lf 10134659219) (lf 9150593946049359642640) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1099000915765919782) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16443547813) (lf 3506487)) (node (node (lf 10477894764999764770828) (lf 8043744272225569259548) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410416439435) (lf 129749620613190) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 3285391)) (node (node (lf 1400995) (lf 119859653066816) (lf 1400995) (lf 1400995)) (node (lf 16443482325) (lf 91270471270436) (lf 16443482325) (lf 16443482325)) (lf 16712114361) (lf 927848735823216664))) (node (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 9396019212) (lf 1515669) (lf 1515669)) (node (lf 1827035) (lf 134154512400466) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 10182981046450943836164) (lf 7822239225953552613400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2072769) (lf 1826886) (lf 2072769) (lf 2072769)) (lf 7449960523) (lf 3227973)) (node (node (lf 778273) (lf 8855301941074556616748) (lf 778273) (lf 778273)) (node (lf 130856783569098) (lf 1062964968028889170) (lf 130856783569098) (lf 130856783569098)) (lf 8255332435) (lf 3539321)) (node (node (lf 1035927981061849222) (lf 116562057658446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761493) (lf 93469628776486) (lf 1761493) (lf 1761493)) (lf 14020102025499227619420) (lf 864780749122306076))))) (node (node (node (node (node (lf 286725) (lf 954870333855924252) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 1761433) (lf 111061815083046) (lf 1761433) (lf 1761433)) (lf 141304224719085)) (node (node (lf 15944059559941) (lf 16107724912) (lf 15944059559941) (lf 15944059559941)) (node (lf 2007205) (lf 909804096918732812) (lf 2007205) (lf 2007205)) (node (lf 12987084341976450695248) (lf 16375513192) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3375377)) (node (node (lf 7822122132367603810436) (lf 8855301930079440338968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2072749) (lf 14093639762) (lf 2072749) (lf 2072749)) (lf 15906726059) (lf 3211591)) (node (node (lf 778263) (lf 117659287601196) (lf 778263) (lf 778263)) (node (lf 53331750412305) (lf 1062970465587028060) (lf 53331750412305) (lf 53331750412305)) (lf 16309182643) (lf 3416479))) (node (node (node (lf 1597579) (lf 13087637548) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 131956428636256) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357895706) (lf 93465468256298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1004423673115541524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 9003002010946742485066) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 1261025489527685140) (lf 9298140881439586730008) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1441222253865320480) (lf 1004418177570586674) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 139104396091621) (lf 3359063)) (node (node (lf 8191210140627507527822) (lf 9298276000423524368428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410819158163) (lf 134149814779916) (lf 120410819158163) (lf 120410819158163)) (lf 16980549845) (lf 878287698908119056))) (node (node (node (lf 1105927) (lf 963877534855512118) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 9298167932724164952142) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605909) (lf 12348883000) (lf 68725718605909) (lf 68725718605909)) (lf 8658067569)) (node (node (lf 1187857) (lf 7822284257551779889168) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 945846088077295652) (lf 12416639129) (lf 12416639129)) (lf 7852597349) (lf 3440943)) (node (node (lf 10537361555) (lf 116558702215196) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 6980100164) (lf 47834057990151) (lf 47834057990151)) (lf 7449731119) (lf 3539297)) (node (node (lf 12953329809) (lf 8265123229802647207990) (lf 12953329809) (lf 12953329809)) (node (lf 64327135158293) (lf 129752305074196) (lf 64327135158293) (lf 64327135158293)) (lf 2039929) (lf 1080953530431176720))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 1515699) (lf 9150666047623862812768) (lf 1515699) (lf 1515699)) (node (lf 1008927827197329564) (lf 13556645962) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17248952545)) (node (node (lf 12013756563) (lf 8043483061248158040088) (lf 12013756563) (lf 12013756563)) (node (lf 1581243) (lf 1004418177033715754) (lf 1581243) (lf 1581243)) (lf 6912794663) (lf 3506491)) (node (node (lf 121506572230797) (lf 7084369473998944649260) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634058124478159274122) (lf 1004418179181199434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13577380161132323242064) (lf 3506545)) (node (node (lf 10773348923200854310916) (lf 7822347334334842257472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761367) (lf 11006427172) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 1080971123154092056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 131955623329876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1745049) (lf 11140923430) (lf 1745049) (lf 1745049)) (lf 16980549869)) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499191) (lf 1004392886789505044) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 1098989367538040900) (lf 17248821469) (lf 17248821469)) (lf 3522833)) (node (node (lf 3691192343) (lf 117657945423896) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 14967079004) (lf 532543) (lf 532543)) (lf 15772246187) (lf 3195211)) (node (node (lf 1319063) (lf 136350985551916) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 90169349013516) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 68727597867109) (lf 3408255))) (node (node (node (lf 1089541) (lf 1116987276527599660) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 138554572243056) (lf 11611234445) (lf 11611234445)) (node (lf 121510733373595) (lf 11945951282) (lf 121510733373595) (lf 121510733373595)) (lf 2105535)) (node (node (lf 5301723143) (lf 1080983770423492698) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 1004396186398179364) (lf 1515577) (lf 1515577)) (lf 1990887) (lf 3440927)) (node (node (lf 1261038684137005076) (lf 6420241642551826022428) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1597507) (lf 122607895101496) (lf 1597507) (lf 1597507)) (lf 1135039063399416036) (lf 3539287)) (node (node (lf 6509830173) (lf 8855446057362144362542) (lf 6509830173) (lf 6509830173)) (node (lf 133605361344659) (lf 8117513225325939146764) (lf 133605361344659) (lf 133605361344659)) (lf 8121147479) (lf 878301992559493136))) (node (node (node (lf 4765048839) (lf 1135007172595253302) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 8265123246295321624660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 13556596804) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 9731956877) (lf 131951059927056) (lf 9731956877) (lf 9731956877)) (node (lf 12953526425) (lf 1062972118612672548) (lf 12953526425) (lf 12953526425)) (lf 7315693637) (lf 3162419)) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 122609103093830) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 3309923)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 64327135043605) (lf 1098959680724041748) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950943288) (lf 878296495538143256))) (node (node (node (lf 5033517067) (lf 1135012670153392192) (lf 5033517067) (lf 5033517067)) (node (lf 1466533) (lf 122609103093823) (lf 1466533) (lf 1466533)) (node (lf 1135030266232471708) (lf 14093533264) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162371)) (node (node (lf 1220629) (lf 7084324427007554584600) (lf 1220629) (lf 1220629)) (node (lf 1532077) (lf 14966734898) (lf 1532077) (lf 1532077)) (lf 66528037642343) (lf 3440961)) (node (node (lf 10537312397) (lf 8264961094718503436332) (lf 10537312397) (lf 10537312397)) (node (lf 61028331806791) (lf 1062972121162809418) (lf 61028331806791) (lf 61028331806791)) (lf 16175186156) (lf 3309941)) (node (node (lf 3691372583) (lf 9150539929242110165056) (lf 3691372583) (lf 3691372583)) (node (lf 12617996332616565440534) (lf 120957285662756) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16980598971) (lf 774708756574732316)))) (node (node (node (node (lf 1335429) (lf 1116999920441557020) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 123159664394326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 2039961) (lf 97867943788586) (lf 2039961) (lf 2039961)) (lf 1056891)) (node (node (lf 95117487743109) (lf 1008919579315667022) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107957911) (lf 1004400583371014164) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1098999263142838340) (lf 876645) (lf 876645)) (lf 3326229)) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 1826920) (lf 1581247) (lf 1581247)) (lf 13429788193594314408036) (lf 3178833)) (node (node (lf 1269911) (lf 8855364991469339918380) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 93467883945996) (lf 50033618231379) (lf 50033618231379)) (lf 13724936101522781798484) (lf 89620667195420))) (node (node (node (lf 2483200005) (lf 13087653934) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 8855392031758801862734) (lf 15906218149) (lf 15906218149)) (node (lf 8191345281055680184474) (lf 11946229810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023663)) (node (node (lf 11745239183) (lf 1080987066810892384) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 14966620196) (lf 3825655833) (lf 3825655833)) (lf 1925315) (lf 3227941)) (node (node (lf 12416393365) (lf 7822194192156302082076) (lf 12416393365) (lf 12416393365)) (node (lf 680003) (lf 1062972119954849848) (lf 680003) (lf 680003)) (lf 1135037413930598572) (lf 3539291)) (node (node (lf 4362346513) (lf 9150449851752004452406) (lf 4362346513) (lf 4362346513)) (node (lf 8929206032956583854226) (lf 101165002326036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16712130803) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 963872585778118714) (lf 11208351879) (lf 11208351879)) (node (lf 32439284424723) (lf 9298239993616737894484) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103322218715) (lf 852036) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 3422724115) (lf 8265096187314162008080) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780440) (lf 122606687125542) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6778560549) (lf 3359031)) (node (node (lf 15944730714125) (lf 8265069172313467502620) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175256455500754599946) (lf 120952655151174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911023) (lf 3178861)) (node (node (lf 417827) (lf 113262583201856) (lf 417827) (lf 417827)) (node (lf 134705007206611) (lf 8117513229723985657876) (lf 134705007206611) (lf 134705007206611)) (lf 136905775554745) (lf 878307490654584856))) (node (node (node (lf 13624254603) (lf 14228676692) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 738667311078342668) (lf 16443138213) (lf 16443138213)) (node (lf 778327) (lf 16375513168) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 10182728842672787832836) (lf 8855211858086892765208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980074653) (lf 778308) (lf 16980074653) (lf 16980074653)) (lf 1925227) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 7600923344060025405484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61028197556239) (lf 134155384815696) (lf 61028197556239) (lf 61028197556239)) (lf 1990771) (lf 3424633)) (node (node (lf 819750800901554310) (lf 9150593972437638709312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134423) (lf 90166933356580) (lf 14430134423) (lf 14430134423)) (lf 70926889492573) (lf 878301993364799516)))) (node (node (node (node (lf 1335431) (lf 837764099630121004) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 123159932829786) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278171) (lf 120957688315946) (lf 51133398278171) (lf 51133398278171)) (lf 1007727)) (node (node (lf 774698310208405636) (lf 1008922875703066708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617327796375) (lf 909808494965243924) (lf 100617327796375) (lf 100617327796375)) (node (lf 876579) (lf 1098999263142838342) (lf 876579) (lf 876579)) (lf 3490073)) (node (node (lf 12282159239) (lf 8265096191712208519192) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1004403883919212594) (lf 1581121) (lf 1581121)) (lf 13429788193594314358828) (lf 3162451)) (node (node (lf 1237135) (lf 8265105209906579554348) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 9395896332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980582645) (lf 119857706909763))) (node (node (node (lf 1220741) (lf 864791194952532022) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 111063023042616) (lf 1810525) (lf 1810525)) (lf 1958079)) (node (node (lf 11745222791) (lf 8264825971336519286800) (lf 11745222791) (lf 11745222791)) (node (lf 8120705081) (lf 122606552924196) (lf 8120705081) (lf 8120705081)) (lf 1597603) (lf 3162411)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 1459212463387459588) (lf 14965932100) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7584210991) (lf 3440993)) (node (node (lf 10805813393) (lf 131953610063926) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045651) (lf 9932767252) (lf 64327672045651) (lf 64327672045651)) (lf 16577880247) (lf 981874338628845584))) (node (node (node (lf 1187973) (lf 1135014320964337722) (lf 1187973) (lf 1187973)) (node (lf 12550856883) (lf 9298140915524447191126) (lf 12550856883) (lf 12550856883)) (node (lf 139103322218709) (lf 14764703814) (lf 139103322218709) (lf 139103322218709)) (lf 17249050817)) (node (node (lf 10403094675) (lf 9150666003643397701648) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 12819185706) (lf 12550824107) (lf 12550824107)) (lf 134156258156708) (lf 3522871)) (node (node (lf 10478164982626875818004) (lf 7084333445201925619756) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173398212802) (lf 129757338239046) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129856946281) (lf 3375473)) (node (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (node (lf 14832803989) (lf 93469494558756) (lf 14832803989) (lf 14832803989)) (lf 17249018041) (lf 963859940656201752))) (node (node (node (lf 13624500363) (lf 14631329882) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 14966423564) (lf 2007225) (lf 2007225)) (node (lf 1827031) (lf 14764802140) (lf 1827031) (lf 1827031)) (lf 3178765)) (node (node (lf 10182981046451145187332) (lf 8264961083723387158552) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953428125) (lf 13556768842) (lf 12953428125) (lf 12953428125)) (lf 7181262891) (lf 3260741)) (node (node (lf 221207) (lf 9150449846254446313516) (lf 221207) (lf 221207)) (node (lf 122059683872910) (lf 1062972121699680338) (lf 122059683872910) (lf 122059683872910)) (lf 7718199347) (lf 3187075)) (node (node (lf 3825524773) (lf 119860592590926) (lf 3825524773) (lf 3825524773)) (node (lf 1843415) (lf 97867675353126) (lf 1843415) (lf 1843415)) (lf 14020102025499227553884) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p21087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62e3a2818a8d4f1d1435347158e8a1c52374c7450e691a363a2868c8d3f1d1434f400f8dd2003a35ec6e90d791a1637486848dab1ba436a46798e7219e2341c7390d051d8e3b287628d931d94364472b8ef21caa3b6c7870f091cce3c387328dc71e1c371474d8f1a1d3233ec78d0cf91cc63c687308e4f1e3439346e18f1a1b8236bc78d0dad1d763ae876c8e371dc438d47118ee21c42340c7710d011c663c087188e931dfc3a4466f8efe19ba38fc77f0e3d18963c986248ea31e3c312474f8f2218923a6c78b0c4912863a684a08e971d2c25047498e921282359c75109411ac63a784a083171ac40c546af8d66062a355c6af031519f6355818a801f19f400746798cf2003a33ac675001d19be337800e85b70c4416d42dd86220b72214c4750851109623a842487db11dc1f643f188ee0fc21f7c47707dd0fce23b83f286af0cd41ab435b866a0d6a1aac33506a90e8619b83a09acb11cc244448788e6121a6a5c1bb1a950cb60e5832c9a3f076c68f4d2b867634aa656c657195934be0e38d0899f70ce467d4cff8b0e33fa1b2c33906c9333e1988cce99b3134466c4cf9867233e2673c33319cd15d618e8574997f117465f424f863a093a12ac31d04a9085e0ee82168437077410d421983ba086221ac47d08690d9e19c836686c30ce41b0435f86720d7a1bfc48106fd0df6240837c870712041c142a786360a9a155c31b05550ab618d82ac87630cec1d842e586320b920fec1db03f907e60ed81f8843b077410e43b986760ee21d9c33b076507de0ed81f687f311fc1fc42a586360a92154c31b055109960ef8264843f077410f436386720d8a1dbc33b076d10f623e843c887311f421c443788fa10da21dc47d0875124e23d84929a5b136c6974d1d8676347268bc1dd1a2d12fe25f8d2c99a30c6c6684d638a9e15ca6b0c1291abf1cfc34ec7790d3909460fb81fd09d209426aec24d017e02dc032442d885a069a356c6ad0315356e2268d309ab300e41a1472d8e8a1cb236cc7790db1355e2ca8d5586861c043b74d5381ae24226a8c6950edd148629085270981092e320824b034d353e05f80bb00590d0e19883429a9b12c401081fa9a9711cc32b8488876b0cec1da4d49863a02dc2ba4d47835a05040af4c93878e324a6a2c1510166069a6a1c64f08ee34f41cb87310e661e343c3873b0e5212240bd83f09a83193c2278d371a7f06bc3a3815f0d531bdc3544d31837634c269ec1450bd60e5c212448d88e6123269dc54b0a92130269cc31b02360a923bbc73f0ef21dda69bc473035e113c24448f985860ae415f88f88faf0b0c15f87d69a6b015401f80649a671b3c37c4c9797b6325c1e28caa92130cc401c80fb1a1a0d0a1dac58707692406484890098fb2ab45c183c5169521b662d8bc9078a31f21dac0eb07691fa643682bd0fd134c62398657091233c41934d2f808a08e40524d2d896200840fe49b7808201540324909857a0adc4db490192020ac44844d2b81c20eda694c01900420192693cd1b1a3d349601f81071a4700740324d2188fe11ec20c4d1f80aa07f268ec47d08fe0ec268dc4eb09d2190212dc1d704b5324619d83b498db0af44334c6598ca31b41b58c769917322c647836b1921346605482429a2f143c03f821c84a70c741294d158aae154c260433f86620cfa107c1d500d2083a196c66b0659344e5108a2f0886289a33dc33509fe19ec6894345806a0d12689c1d500de083a1a2c4cf06891c0639c87008d2b1ce434a4d1185861652687c33102b6333c6758d0d8e061a5e37486969a1714fc18a80a904811d863c287870ec1342605b80d29a0f14fc28a85669a0b192c1924d038662133c1a046918d221b3e3bf86ce9a03262c28a8a2a99ff03ac1dc4cad861e32b267ec045014933ee03b836091930e2c1c288c88d871bac351c78d0d8507ae3c386a2814b07640f540a18142004c05241fb83b607ea67cc07706c533de18b8665059a0cb267ac317065933ce0a1842687031204061838086cb01dc1b24cf18de61d0e3a2874299df0c4c1588cac99db010c06f802c99b7128466d851c99d70f3c06b80fc99d30af415b89b299cf139c027834e99cb153c2b84ce38eb21ada670c5f90a39337e33886f899bb128466dc7570efe1d2266cc1d1006608a40f34cd789f6089c28c4cd586821474669c6fd0eb31dc43ac46778cee1db42cb4cd18b860484154470d8e1a1dfc37c4ccf89a600e41e78344999b0f1c06c80fc999713540f34cc9835e062c24486ab0f1a1cea349c6b90eba1a4a3bdc69f0e8a1dea661c191031e094c31b82aa8aeb153c129451f8672330a28dc51f092e146a2b7c56f0c5615d2663c4f90a39330e287807f06c5001e00380051985037e06f80dd034d0e062ac8380998b0c741284cc38af6096a660c48107011c163bf870c8ce319c438246bf8efe1afa3a9c7070e1d1b0627d86c08e4719dc391471389c60d32339c6730ea51b4633b86d08e0f19cc38346c18eae147233dc3590cf61b02126c31d049919ee33d87128d171d0429cc7650d1514d629c84a50a69046608f811d0059045e08c8117005932fe2f6814d087132f605480cc99771b843c68782864f0c3c1934cb98112032265bcb970452308a65acb8f17e6089c5ef4cb384522e9a658c4c70b9a164a657c87f072e21ea656c1bb0649) (ReplayFast.packedGroup 6 0x393c04646cd8d9a1892688c4d31a210c6618c831d1b9134462bd80d71ca6096c36986cf0d2a1dac68880fa9ca70adc15c8d5181f635442ca4e5180d2023a727c6810d6d393603a82169c9715fc06d839e8d73079c2ca875d0d7139262bd85949c8f0c6c18e8e4580aa07da721c3110bce1d32720c6551b5706dc6d54e3f83ba076c1274e3d8bce17fa6f5c02d1a9e37aa71dc6671c7307242494e3781620de22b6c6290c6e15b271ac5af02220fca6b3c6491acd02d605980b50059363e3c78d8f064937d60e58df488c306e41c384609c3716d408a82929a5f08246e540bf838e0c5c05b8d2f017e3314126862b19ea0bec17c8e1a9c6704442d783f09c5f0b443328cf49447110c5114e2d97e6081464240bf85f6071c05b8d2f00ea38bc12381dd1c5a0b1405f8cf50c520b9c17c821d096e00f4718c119005a09841544e2f85ce0be46dc4e2d9a5e01d405b82e705f236e410e84ad03fa00440514ced80ea07746764e2b8576043c2d882929c532e8c1148bf09a0334045134e2782420fe2475c44311d535a62f28d689c4b06d40964e238b5e17424b6c10f022225b2710c44d12a503a607480e5034d369e0a18da69c3f246422888e491e7056c49a48e191e6113c4704e1d8c9e36ee0da8dba9c370b1412880110036028a0a5c3190296069a6c5c459092529260608d0e91b728e41c388da91bf0e1450248dd83761bac6c548d591aa299c46f83871491235646a838b0712291246ac8dd070a235270cc55901860e0a70bc223156536a61048da89c2b08242f581451b160b7437186ec9c2701d4708c5070435383e36182409c1b06ec6c54e0b91a228a41c58a2c9bf302245c741f38bd637e205fc0bf03e6094a704c2310a6937ee2ac8dfa9c0f0934702c19f05591436286821c8d3f1a7c36e4e03945211444a84e01889a06d46b3cd651ace17f236fc6df0c4937fe1dc83e49ad319246b44dfd86760ce421b4dfb8186094a6fcc2091a1637c416e4d718702345c6b84df79bde04b234dc69b02b91a3e32381ab0a2a02243474df58cd6124a6f9c6270c5610ec0cc8cc09be31b8c3624def8d3a1aaa6f6c4c906811aa635485fc9bd708446624de9828610926f3c199087535c60618d709bcb1a143814de380fe086a6f0cd3d00c9377e6b38d649bbb1a7437783249abf06bc07a8d5f1a6d36160dd8d849bb70c9c0b086758d4e1bca230c0ab019505266db8342821b1974230410b821a042c12d86d10ce9051e0a3814900593766087812c9abf357c0974dd58a7e02a439d87410d4614e43b18d0b1baa032a1bcc54706f1375e2a382409bab089c2b34dd38c960c9a6e8c1ab0b6637326e7c0a9019537362288649091532f63a085391979372e0a085e705b9372628382189b8f192c6e14dc58cd215ca6e1c3271b8317fc3b686ec9b7f082416e4dbd8e2a1d3a6ddc48d1abe04b26dcc24d04a6154c10e4db78d7a1c0a6dac0a90412032c6858db38d461a1a6d8c3251af204b265cc5f10879025e04b809300591d5e21e843b074611ba2d9c5e702820c442288649035e11cc39d873d0dc207ac3b682dd05b6057c0b085ff0bfa32e403484fb0af6035c28c87570d7e1b3c3a4820d04b616cc2a2874c9b5f0e2c6c24dad82360aa26d5c3271b1e032a3c4c53f1b2e35f42b346a98d521e226d4c1451b4f17ac16e4da582360aaa6d1c05503f5337e66f834c9b4302e41c14d699ad2122a6cfc111025911860e08461092536760a6843a884f050c22585e5084d338e268822919b2338c28e4d759aea159a0c0c5e70f2614fc104875f0d461b840c082409b3703d40af4d998d421cda6cbc1ad1b2136566c58d938de61d0c2464d918caa0c9a6c7c68d0de5363605b8cc49b17195c1934d898e861b2a6c3c0b71ae5361632b832719e2122a6c1c14102c1360603b80a29aff185c1934d7d8dea1da234dc1eb0d3535ee15e83209aeb35d42464d798d3e1bca0c0c18105b935de0a185e5072e10926bac7430ecd35ce2a78cc49ae315646624d6f8a8e090a352c5390d4935b639186fe9ad7179421247618ec217fa6b4c5ff1acf1db439e468b8d160332661c11119850cb618b832c9a8b1bcc3a18d4a8d631c043584d438e9a1cea69ec05100a6069a33cc6790d61349e0e18cf49a33062c3a7468f8196159c34787689a1f15341c14d0780360192682c4d31aad33ce3ae84a099df2f94675c4d317e933862288d6499ab0f0c5dc4ccb974632141138c209993153c1274cc38d3a04b265cc5fd099a17fa125c31d049524062398cc891f30cc466a425183b609423f4c5af1a851f5e0ed8d268913193c24447938c8e341a3c8c4cd19c11e3e0d58cb88f1b11f46a2478b88ea34f233dc06f0cf51e1e3eb87e88f0b0c5468c478191f224023bfc30f1a091de601c8d0e8ee311d467947658326330a389c3330e251d1601b8cca8e73195c6774735807233aa12cc1d704b1090618a8240841b075410646f7836e32f2245c47309150d261998348869f0ccc1a7429386260a4a121c31504850d6619a835883cf07440f3425d83ae0972192c30f06490c8e187832286430c3c190434186620d0219ec33106790e7e19b839e86970ccc1a5434d86660d321cec3370739109e23a842686f311e41bc46af8dee1aba37ac6f70de91b7e37b86de8d9b1bdc36646a18dee1a82347c6f70d1d)) (q (ReplayFast.packedGroup 6 0x15e4594827917150d1e21184fb00d2044c76283f3084200cc58b84cb03c20744041823d1d8e2c2457e84e3066e11fc23e84811312260c4c3839b068e0e6433c442382263b1457044218452088c57543f39d5e044a1f4c36b1da90f8e23d847d0e061bf434283e282270fa454a8ebb02250fb676f86fa87d3044c1ef8a9487c71d64047851d02aa17cc234417382e611ec23e83e31d850d6e283821c86a70f6475a434f89c62afa1a4c1bb0cae35141924113962e0d6c0898aa1153a2ab45538a990792131c01a83430df21c140358083032a06740bb834906ae0dac551434984d60f24263803506861bfc3ae86f90ce20cd4534847f08e211f420e8421154a0cec67f8a9703ae15ec72485c90b961d2427e83530e9e1cb41a483ed07e201341a6434988f611fc2408a3d088a2552135c4e31539044e587835b162e3b3457c8331099200d4089826b16ce2dc41de857906861be41a4874903a2075c561827516450d262718b4e84d72c5c2648ecd161200d41de8e810e1a0d0a089cb0f06b62be401a8b1709923b3423d847108fa120424e811314e62d9c5c183c906861be437f875d026a2d54135804b009a2dcc1b589ff1402242c2118443090a19f46588699025909ae7668b550ce22d9c389836b16e5049e207891282270d6c0898b7114de2c3c57c8035162e13241de83430dfe1d7437c871f0ce2127c24e8499066211c409a826b0bd2107c5a781270a820d241cd83e907d602b41a784430b26172c3a7818b090a2d8a1a7c47b08e22834489840d145217342e5812b0d4218921a4c49d09320d3a093cb4f026a29bc23d847109020d241a683eb00962d8c500890b090a37bc093426b806a13241de83430dfe1d7437c871f1d1e2c8c2ca85cd04d62cc2089cb0f06b62be401a8b1709920ef41a186f90e0a01ac20e835702262d841b58b76822712745878af9077a00d458b84c906861be438f841d07420e74089870500d60d5c37f875d08f611f409a85950b92173450f89111c3a04ac1b586990e4e0fca59dc4e3167525662718b5886b72c5c7708959161e2cf40358eb70c6a2dac264803516de331c1a087030dfa1a141ad8b7f09b23a9c047828b1592088c76d8ae69d4f11ec23e84491dc9331e75b8edd1dce2dfa5b7c3bd1d4d2dae75b863508f611f45a0841d1d4e287c226844f144a252c307830b16922624145822915752cf675b8b6716d62cf41de8cc716de3b9e23d847d14162834221860f1425331e75b8b6716d62cf41de847b08fa331c5058a0d130a110c2228a130616251a1adc7110d020d6a045c6850115256675b8083032a067423e8aa7154205dc552841d1dce25641de8a989dcf2a845538eb7154a107431a8ea708f611f4772c44f143d3b8e265803303cd3b861f08a949dbf19cc27a4edd806a0d0c37c87030dfa1c14342835b8eb20d6a663c22905162b0a1adc06b09f23a041ad8cc704520a2c5644cc780d6331a76dc60f1d493b6623e848119f53b5e23d847d0c1a11aa76ac04f09ce0d32769c7770ba53b462bd85969d9f0f7c6904ecd87aa3ad2765c47b08fa05d423346778cee1bfa73dc4a31cf53b2620e83bd14153ac62f98eb08f23089c3c84ec788fe11f4240836106be008c25a83b89d8b11f4240807f0a1e0d9a761c61108d102be1c28914815b02b4057866e9d8311fc23e8eb29d7f09fc30a492b92221114472492788862462473c8e712562494228892692571114225892a9baf02c46eb4ebd88fe11f450a844314393aee23e847b02e6119a707c0b10a8e383a75ac47f08fa3ad275cc3c315113ade2c18d1c9d6b03841d94eb3867633fa758c17308d13abe23e84810a0a0d7a756c47b08fa184c232400789a61dac3b786cf0e02001c1a14dc38c9617946e142d583860b5467a48eb88e611342c884890eee1742473c8e711d623a2348c0d70af603ec348825c9cfb03a473e4e8180d63a022bec57d0afe0b6a35bc06b09f21ada1a7c39f00160d3a66eccdd1cad3aae6988a0c9d4f0e5421f8ea69d5317b421a4ea7886a10745054ea58a0e08c429b4ea38a0a0d8a10fc23d05de087a750c465029a11ba74fc4f91cad3a7603584f906b1083e27d8227041d389e2e18e269d37008c0514d2b885634aa559cab315aa08045894e9984b61b3c35a4e979ba619f43754ddb835a376a74ac1ef12c53a4e01e80a29d1f036c7474e9189ae00ec0f3414989ae00ec0a44e8f8afe0e82746ce610e9d3a2e2e883250efb1bd43be406d84ba1b5435940498ca20c92007c1d300da01240074e8988da102c2354e8789f61462742c01b013d3a0e2e685949b333664096479189f61e42740c41d06b5331e047844b198d1cbe357872f1c651d4e3a983589cff05bc0514e7d87a63242385c6770e1535060a08d409cf712b429b4e79895a14ba56ace4715a939de26c85a9096a14ba73ac4a3095a39ce29783070a6539c63bd812893830ac44e04e6f8a0a33e26a9c3cf1aa50f6e2c180e107b63242736c069011939ae37c83409cd3143c03f821e9ccf13fc1ac4e659c561b5c37583249cc71c8c3854e6188f202c40c54e5f8036027272cc4d71cb11ade35a86bb0d6e1c14341875906b202341c485189cbb19d40af41498292079a72dc4e30691396601d81e70d761c041a04e578ac2146272ac42b06c9394e03784ff06b5393e282852e9b93) (q (ReplayFast.packedGroup 6 0x2d3e327848c9697262c1ff8986969304841564b45859e349a1f8c11507e12a865508db8968318ac31b82d10bc1122e69f848a967f09941464b3d85fa14d236fc3130b6a1b7c70d4b3b8c9211346b24b318ca6123234dc1a90d3604a2597c0f51a812cb622b843a965716c415d85d29647195c6dd4b2181ce069a0bfc12d0ef617420bdc121055504be2d284de825704bc0bd812a82bf05fc0af4af3879e0522576c65115c1241e161890680b301640fe4aeb893201d4574c2f101452b9669983d295c306cc6d84add807a2a9256dc45106912b660a982e4954f01645534aa181762a8256bc65103663992566c5b1021e346255fc05500a60ab255dc64f036a1232556c10f1b751dae3b58a68954f0a640fe4aa580e60594051476b85c236e2056c0ad0ed52a8603a824c953b35842464a9983762a0a54bc34913412a0e32b8d93195929ce0e38cf494df1ac46674997870e265a3bbc777091929a605b824c946f00f404f408f80720f3c2bd8d04801b03f4006808e92b3035c1e947738e9a1dcc2e848f982e639f2475c1b71b1d23662638e8289e306dc27847e18c8a23aa3efc4431ad11f5e7148c848f23192470047898caa1e223a5ce470fad13860d784e0884711142114749899235623a2c4c51d3d1b0e18a8e608d6b06e46d746a1889235da340c1b11af512262398488866f135c19b46258382362a2fbc1ad1ba517d60d78dcc8bd307443a245cb8466384a2e4c0b91a1d16b623e8cbe8b2706340cc80d28abf138c2728c148a8336e410b451d80ea01c46624519829a10e227ec6370c66162469d44f186421b0c3c244ef836604a2270c4451ac912fe3ef87e10981127e2a884c0893301d410e42d58cca0b5224ac1c901a5108e0a18422890b06bc0af4423835e0582210c1ad1b050fce75c8a8287c7193c71143e186d6280a1ebcb711d8a2bb21e9c57b04b50de623f847d088a28521b3c47f12910d7e1438ab7040a09fc579434f946e29441c388d884d70eec1a78eb704d60d9c1e2835f040a2cca1b3c3bb069e09ac1af820516590d7e23d847f0bba04f420c434f95f209ac26581d1077603bc57e8333026e11fc23e8481079e0f2c63e8b8915ba0cec67f83b31a3a2cac06a8023003a12bc2bb84b506ce2dc41a7825b051e07f21a7c6d1094213e47568b8a84d70d7c1a783bb01de11ec23f847d06f20f4c1e78c7d04d62b721e9c3bb08f611fc23e8ad7168209ae1d98d1d003a12bc13543798776068423f863908fa0f4c56b837916810f4e1dd80ef034211fc31c847d079e31f456e8379867633fc68e82a9095e347a1a7c35f077603bc31e81a1033a18e475b8ac915b6076426e834e86bf03bc1e283c715762b5c5a584dd03b20e5431e81a1033a18e41a7c04100aa0a0c13b80a5055203b425f8deb03ed0d1e2bc84c900720f146ab4137826e2cea135c1fd058e0b2420c413789c604dc13583bb079e0f145b08eb716a909ae09b8039092a09ac27184e506861be4367849b09c22b6468f828f052a2c8406b825a826f138c1358495093609e454a834f1d9a04dc01d8b5516c20f0c2788d5684d70de476084e3165e125424d8b5506be09ac1e983d7068e2d842e68d5716750d1e1bc84e3165e09dc1a343d7878a2cea1e9c03916750de627284e315b2068431c82a909c2347a1afc4e3165e03bc13c8347840a0d3a1a2c4b5094e14da09bc5dd026e0f84690433780760d02140c1351d9d09e61428a9484eb1074598417387a63ada089c1131d5e05cc54a420f87ae3ada0b9c35f068e044c0b98b171d8a2abc1078acd157613ec1138069098a0cc401a842115a23b3456483bd068a1be438186fd0e3e1a143ac8279011e147455c844b1d1d083e7628aaf05022aea0b9cb1706be044c10783531d8a09d419b817305022b9a0b9cec50af205cc1408aec866f0d4c5a0857902e62d2a13ac353098a3b1413a8ae516762d040ea822709f60cdc66e8b3e84eb3b14140827507be171c690813715c617341bc4281806a13141ef834109f6089c034803507c509d626283df04ea05cc576427586a62b9c198847b08fa0f0c1a286ff0eba3ac42c9420f962e1314762820f04ea2ba457283311d9a2b9c1de83450dfe1d741f9857905010fce762837985162bb2140c5f90b2509d657c8b171d9a0a041f984c5090a0de41458b830afe09d459543f3962e138c1458b6086f300d419884fb044e07543a5874919b61a0437c8e5108a60d12140c4fb03aa13141408331084225645bc83c30af21ac41a2428189f6089c0ea84c516822cec1408b44841f2c5c2628ec51d9a0a2c1078ae516822cec5a28b4b03aa089c27d8281866e17e42bc8cda841f3b141a8820f15da17341408ae2841f108c24284fb044e01a401a84c508f611c423e848111f20fcc1a085f70bea16b437c87030dfa1afc3428759041e08347288e6d1cae1464188844b08a202a42af8a411b7a0de2242c28b1711108e11380351d9a10845bc857907e5108619883c90f22334c1a243f389f60754262833106821be437e87490eb213bc28c435f962e0d7c2648b4886bf2c5c0898aab1d8e2dfc7628aeb090a11f4240835f09ee2d2401a8e6b03aa108a1a3c113162e0fcc1a38aab090a10847638b7e890b138c5af44218842132c0e8847d0902108c27b835e88433b1421086b51dc5108e19b87490afe) (ReplayFast.packedGroup 6 0x2ed460b8c2502b61cd2479cc1b1772088c4794bc997922ee24e9cef113a530266128223174d2f2660d8b9d0446056c49b476b8ed62f241e48bb88ed70f341e58c5a87a730d45d08c8318aa2f0c06b83d3006634cc1a040e597d631cc1008c0881bb03443158eff019e034402d8efd1a5a04f478085c70b3e1014164876b0246037407180e50c263bd23b5c30701a238a40678f01081a10142cf85c700b63bf4696803d0ed633fc7388613061209f46c08e511aae2a0c77acc0d1e060d1c6438bc5186e2fc462b80370af63bd21a3c20117ca2fd45d8834717d93c0e6078c131766300c1a38c0a981b303463f820117dd1dae0688e290c7e033c31e876b034d3c0606780d105fa3bf409e863705ae3bdc1798efb032e04740908419060e0c24067803d0c662a846c08e511aae3aee309827d1d760f9277ec03d0c7e18f42748aa71dfa069a77fc61309253bf61838aa49b0716942ce85a71b053bee16b86371df3099c15645638ac60b5a0fcc4e903f110b616b86371afa3b7c20c842d076d3bde2d3826d1af93b7e16b8e27083135f616b8b490831158e13682ac82bf395c6be83491dbe158c4898a0d01ea057a671cc1917c62e6c27d8ce29ccf091c2854d91996a089465b4d7d9cae0d245134c679b2235f46334def80de399a541c63f0c7a03a46484a67971e2f945f08bb117ea1de45f749d38a76274c5418a671bde289a77ac3c91a093bce02786789de3283c506838513f9242606c83c512113a06319863709d207f47778e811a292fee26784c917f5326626584d109ae3262777c4e903f53bb664483cf178d3bae3e780e1051933be67784d509ae316a774cbf317e22fa45f38b2f17d53b466258ed118553b9e02183d901c13b9643683c7079e314a74dc0151d353b863ae8edb8af2165a764c70d06b13b0e63a8225183931a66348c5718fe3b2463c4ebf85ae099c5a44def89e63b0a285c50b1bdd39c60ef8e709be300e41e78d049b4f161c1db4d4197d608a45cf4b2f8ac20f82482cbf11842089464248e991d22412243ce57090d26be319862b1d7d19d62228a0a884334c44d78edf035a365c33a842094870aec6a049d393be278c48189d912822cbc4e649a985e60c2448289df13c627843268d650e761b844ba89a9128227344ee82091b4d108621081610286274a243c9e313c219344ef84870e761a8c4ba89a913ae3b6c4e649d58dca1b246eb49af94c227544d089af148637c46d4490591c62412216c63f0c7a04842168e269dbf34c44a64edd802e00940514a43935e275452189a11db708246eb4ed397ae0f0c5e64ecf828611142424d8f8c6618dc6c74cf38caa0c92533c53b14ce1bc43b18c67145928e652983851471319e32a85668abf307463b8c7318ce075427f84c70b2e157c19a8cf299ab315c6438c7918d231841e1836b13f92f0666a8bc09aeb194c6ba4d958376195c6ca45658caa1592766c62b0c6e3b1e2cf85e09d8719542b28d7d1b21299e4748e0d1b22299a75dc43b0771350e71480a284230844049823c91d3238c0d981ad11d10e9e0a783a691bf237c51647778b5e350a1f1c64f0eee0f8a75cc591089a359a75bc3871215366e2298d9a99c319146704de39bc6372a6cec4591b3927e632889f8875b1b2436d43a987520eb420c4eb58a5a1302738ce7100592d3e3278b4e9d6305ac0e643b781d60eda59fc2ef167d3ab63a18d589d3f06342494e8f824638a2741c017004a0272740c2630b11397e0088e5e96c718cc31b8b6293f319144fc479188a21e4273ec4d90a5d39c631f863d01c62c82735c1c90172034a2adc4b30972156a732c44513b9380e7018a3081c3038408343a7874e10f236fc4770dbd33fe19c8cff1ca302e41bf49f58c9e19444fa43a788760e9c23748e3837606bc0da88e29287128c7284905920a06a44a14e6183ba076411e4e5793c2277c1c289d69ca312942ad4cff896233fa284c50906c5392623583e49c5318fc31e8e2380e601c40d34e1d8a16086a709c07b034d381e2d78cc69c0315246f7c2f304312b660ee81df10d62b644284d27831e349a6d8c2c11b6137ae1608d449bc732ec71e4ddf82120ab26a1cd430919374e22281431201373628582189b7b142c6f14db181ea11240af4daf9ce2174a6c9c0530245363e2ce8588969f2d3c2d78ed29b1707740ed81df1c0d360e20c8d7b8242389c6bbc5530aae18dc19d87cf1a2a076c156469f8d3e386a6b4c1ef1c351a7e34f8e249ac3183429b4b89858e2e226acc1b9070e12326abc4af096a156a69fc1211a7d057e0d4815f0649351607a81b308a61dfc0afc6ef0de61a74353815e9a83043c2d88b549a7f04741d9411f85520a9c08f81fa9a4f067c0694d19821e16c47464cff896e156a66ec2d114e51f860da87e099b703d45aa4cd383b6077c153415f82be04a2663ce430bce32fe3c185fc996314042994555858a29ca24fc555093d174632285910ba131f600c802701453056131825f1a2a009c6dc47cf83be0cec2c384c08f9b1f343e784c09713098c6d64b83836a03d46b08d3696f307740ed8a6896e305340bb4b6f8bce16442fe4b6b889a26425b3c07904352d8e21e819707f12d860888ae096bf0b043bf47919bbe38f236fc5e70dbd18760da87e10b2218743c84b5988ba36725aace710ba126ae4d683871355)))) (q (q (ReplayFast.packedGroup 6 0xebe1d7843c876f03841db820504062f72494ce3f005a353c02a825284ab076c12a48af836e319a451c1b7064d1fa6223839719551b3623c83150a8e1b3412146938d2603da3b7c76b18aa320c1e78bc28ed3128c25685308c1b111c2c88c968b4b31e462b83c517890c8e32a87690dea0c8a1afc43f091103fe6eb8e370e2a1b2a07cc35f162d001607f800501f1091e12385988ac7088c610455f837638522abc4410fd1154626b8bfa8a4305c4773450b8c9e27e2243c64d13e910b62f68b2c884316fc5c443d38bda2d620bdc5c302f501b60eb806c8217043c08543b7981e07fc5f843b38c1e0a32027cc4918762e6c5f184cf009e36dc66c40eb81d610b44f140eb857e0b0c481404f86820cdc01a8b90800f013c766806305fa18dc075800707661e0413982a68767001c2d280eb009e017c18380a501c1001e07580070ade013c766805f00c60bf42f986330c5618dc184861505e60c1c21f83b30f021e1c66982a7055605ec137827104c6063c0cf8d27025e148460a80831b02127c285840b08b6108424343b38be6312461d8c4b099e0384137828518562edc2bd8ccf079e19da075c007009e3b3402d806305fa076c2748eef0aa6156407585a50b3a130419c8787076d03ae02d8eef016e1564319862b0c7a1d2c003856f009e3b3402f806305fa17cc31b83090c2a0c1c21f83b304de0a1405282a919a2129c0c78d271b020edc290850b0816395c1e98d3101d5142e541850a8a4331dc63985cd1819142e66a89a9191217342ab43b78ade31246208c47187a2cbc61f43b38c6618ac183861506123bbc2a9824709d2076c2f9812f07661e1c74083d11dd50ece6248ce31b021542075c9f7057a24a2003c307000e153c2cc854b009e3b341d8806305fa18dc18480eb0f020382075ccd3054e0aac131852118fa349a003c501009e3b345e0800681c3311c5f182011801001e315800703923bfa003c04f05fa018c02d805f0762001c693859301c20eec2f9863701d61e0415482ab04e23bbc2ac83d30a163032075c04f1876311c5f18b9b029208041118c011cce3062070c63708320fe465884ab094e0cec28985f30c660bcc3098309076603843b5828d01d60edc016843b06ba157c1e98a55147230322afc8e913a5001e31580d11dfe001a2a8cc3b187a2f8c60c8c41187e0cdc27f806f06d63b22003ccb1076233bc06880cf0a02017c031804f05fa17cc31f86330c7a18ac1848aa515d636040d38e51128635743a5829f051e048420c83bb000e0f4c2858c73040a2faa285ce57085b0af448b43d387a631cc2e68c7687a70afc72b4007989630ec61580071da10ece6228c7f040a2fba1d8c04111e5013e18383b10ade013a1d8c063009e153c2cc82fd0c6e0ec42cf860d1c763bda1d8c05f11e6013c2a7859906120ec42e3840d080a0b241d9805f00b6018c06880a31d363a3a1d8c04f0c2638ec13383090a9e380402f88f300c6166417e854d055e17cc31986371afa0b5c75f83bb055a04240cb811d1a4e360475d85770abe0f4c1d88a0487a733bc63285970ede1c0419e8c4d06d6313a1d8c90b15da275a1b2ccb51b2232dc1118ba484970804608404f860e013a06ece9512d5013e1d8804f0ab2154406e859900c626bc31b8e5105fa167c77b824b08ae0d921d8c04f0ab2037417e83090a16166402f8063135e10fc13e827b055e17cc7288d811cd6349c77d85c707a6155c60685611b222a5c4be424b85fa349c2b141d19306262c1c2898c809f0c1c027415f915222bc1cb88a2809f0bf406e89af02be115c20583ff085a355c1d8850b0ab633fc02d805f03920c24125841300c609f413d82d71df604640cf829701a6019c03b8ee903a2326402780e504fe26a666a83470cf31584507404f978e321461c8c591846318c6088c6b18f600e406b833109c6013c27f857f0cf110b602d805f02be0724184824b016e0bcc4d480d2849713a45538d430495057e18480dd04f626bc157842d05a21034164815f15410f4e6438c5707a62f120afc6330c5618f43a58063087e057c0724aa181ba10b42cf85c704fa17cc2ab49a9816e2a822abcbc718b20f4c644442d80c6155c17e8d570b3203744d7843f1df60bcc0c7819f1a4e10b4041845b084226a22abc0dd00c602fc16b85570aa609ec09789af087e0abc5cc83d117922de46bd84c0826304c40d34c0d98ee31441e98bbe98132fac0a48c509793098c6c74bc18b4a14ca436c12d1af20c822ccc0551ddd037617e80dd039218ac77f424b9a123bba06ec13d0c6e092c06e859f1ded037618380dc87a7134c01c83cf1aaa16621a3cee5178221b206ec34707a610342e3824b01ba017c47983b294cf2e8c1008b92876733bc2f982f30c260c24133827d1b9a3034533876b179200ec1a187030dfe1af43ae8e910b3230221a3c3d3081a10142e3824b01ba164c02f813d016e034c0df830711e6357431982f31b72345c01181070c2610ec1d98f03068e31a21e9c24b01ba349c09e8efa84970374693859300b604f4319863d0c5618dc3a58eef052a0a3c16482470496360c0df830707a535ee441834910cd2e6620c8edf08ce0eac6bd43d38c260f4a479c4db01490f4e2f9827b19de09f453383d30ed623cc5ce8b99174e15ec003859691e71dac01988f30682052438182230d2e) (q (ReplayFast.packedGroup 6 0xe0a1d1c42d025e11cc506818d074610e40cb845d070510b61ff818d87b204be21686b70e1e0434383842d0d7a1adc38783bb0006162c30886330e22124c6fa818d038a1c5c6fe84390b063244014812f093d1c5e311847502fa061c30d84770e36336c49146118e1e000c30887168e43105438d47178e2e1ada38dc47508ee27c41608922825f000c26e84d9025d1c5e249819107051c4638786b7085a11d423b845714291c3e35b842d08ea11dc387862514291c3e21687070d6e10542168477143a000c2c58621030605f430d84770472243a384c9db143a37ac487470788ee25222c0c5810b06146235bc42d0d6d1af621686b7085a11dc2098a1a82ff162c203817f1249173e192877d0b9d10ce0d1819f08e219041fc843306f91aa6203858b02fe244a216c0030b16188c0be81870c3611cc1ff8407080a244c514817f858605fa11cc4530d52366a0f0c0f515d506260a7802c81433704192400380062c6c23c847508ee11cc0f080a1085a062452c8a4106fa15345308407080a249453185910472299417e89f287570df41bf86370697067c1fc418983c20d2c0c4837d06fe18cc0cc843c83130d2c0f0837d06960cec050818908e61adc1d58881093d1ade23b8473142d174e2f6843c8aff0df41bf86331bcd0d2e21680a1163611e423b8473147a0d2c5238591080a2912296c6b719b114860a98cb88697028400181e1085a11cc23c83d312ae11dc51e840708ee11cc23c8a3d123a03d42028a4506960b0417e89e8885b02840f0818907b211e423a847307fa28d444f8a4f11420df45b183ab093d028620983ff00062c6c23a8477082a10b452e80a11246164452f810d12ba03d41a582c105fa27c2216c40b07fe078458d8477085a0e7632e839c885b286c50e859114110e7622b8e9f085907861ce83ff073a07840018b1b08e62e145a383c907fa28321cec47708e6285c0f08df500062c6c23b8413082a276c1ec8a1b121e0b041ce834a8a0b11dc2398479082628f21cec3cf079a2d0a1a5c62302fa061c30d8dae8473188c0be861b0582174c3be8cf283c32c6c00181e1085611e423b8b5b16f62d1c26983c317120e740008e63069507860f0847508ee28520f0c23903c1117631b83f8871f0aec66889c684730ffc1fe8b1b000608e4215835507862dea1aac473141908e60018b4683c30ffc23a8473143d000e58d800303c2158423c847316722cbc384871b0719078626386bd0e2e1c6433886fb165e340c01a8a85067a0f0c54d8b52814311d423b847308ba292a022c045013500be38d870880072c6c2638af7000600bc01a83410df219c4050402f95ee000c58d802f07860e74390870701432cbc5ae402f95162df40178b8707a202841e7852115510286239852d07b100be26387108007000c017803b006a2ad411c8a7c805f2c6c263857f0681000e0c48b1b08f211cc3918a9700060e3c1c680c70aba14cc65884f70a0a0784050802f01120df44a241e188ea11cc08683d3143d00be23c8475150e0d54387870703c1000e263847908ea1c5c38c86710e0a1bec5978341199e0cf40178003006a0f241e18357157a14cc54f8a8500ee33e42e4809e953f2a1c5b48b650a422a7a55ec50516992a5e0c4847908ea11cc29b853509ee14142ae838d0e2e19c43828b2f06aa2d32549c4ad0a6529de38c870e8e4711dc2398b4a8313062457b452d87fe28320c4cb1b09862c540c4852d0e461c461e4871106791c8e5c386bd0e2e19c45978b568e231be437d86710e322cbc5ae86bd88f211cc2b0838c8a5b136c261852d0aff1be43388b2f15f514b619b833d07922b2a1ecc47707b2282222ec40b14b10f6623b84730816285a0c4cb15098611e4239818907b200d41a086f90df619c438c8b2f071a15845ae84db15790f6658d84c307b20f0c1ce87230dfe0cf21eccb1503120f6425284c308f211d422e84db158e39545608abd165e1c2433887110df20d5c001834088bb2c540c483d9087e14b4597845c8a5b1294261847908ea11cc38486710e361c4437c838d06821584001835716d9117623c847308ba0e342b08b5c88bb130c23c84750e2e1c6438286fb0682000c1ab8b4d094a39545a943d988f211cc53b84db151615841c687170ce207865978a8483132c6c0f084df07b210fc54b857f018e157422e85130c4205f40c4861b08ee11cc29680c90d121db42ff8a2b07fe287222ec53508ba028453e445d88ea11cc22e810d143d0f66261803b1712129c1a0857f0df21c0c2ae87050d7a2cb457f86130a6a08842f48b0707b22a4a596c47908ea2cb21ecc3d91a552e261e183431ada0e725b6cb8715162db472a8b7c873b11d423b857907392d6603b802c95370f241e78b571536148609a852080e301c403b8cc0965f11e423b8e5a965b01ac1ab4aeb85822d5254bc47908e60cdc4fb838e8aff11e42398a9684b715fc12d4aa79b9a39a4660450d802e009404f42e385c6143235cc4d50d712a962a78dc48177006c05d81fd0ae92a8628f83630176331254bc33713ee0e3251cccbb05b927e632285e71b9632ec2fe49f78e361bf20b0c1ab011205824fac0b11add274e2a381ef0f0926be295856e8b6f16e42db84c092fb0af44be45258a4a3ad24d4c6670ae525f67128d79195925ae3328a729287194c0dc838b0919) (ReplayFast.packedGroup 6 0x162c4e383dd027e115440b880106720cec56d845113860b042f185e5086a1f8a40bc3390676205c22889c30bc6179421a88b0827f271c1ee858b09060ce419d813f086a206c42c890f11c6352c39e87470eda1bd44f4877f12b60b043f148598b16216209fc58b0906178c09f8dfd1036270a3fbc33b0b5e16c43fb413f8c66178c318864908e60ce419d813f032e06641fc8cc113e211443e588170fe6202440281b5062a04442d789da93e3178c2c589c293b7151c746485986720cec4e185e30bce179421a82e710b1271e2c583dd10c6271c4ed8d4b0ef9276e43186490e7a1d1c3b686f513b606d43be8b5f13d3256c45849db90c61f8c2f285fc938f110c43f49c386aa359c0da87ca934311543e846a98a7a1aa205cc0b9198115a632a8568924b02ac0548924932f3974451495d80560084013801904b5256e2f2864b0bf91c361b587170e1a3a7233bc67706791d6e770875a92af246c2018cae92ab148423649438c92374a496c53f0a7a249641b88c310e5248e2898d90923b0ce472845d386720cec2e9489f8672227a45ac54f1351206e40688b51035246e22b88ac88ab115405f890f8056008401380190c21219e28a8d748fe30be43f8477d85f6219a165c29b03f9070e0e182cb02361df4154490b85fa219a352c6a50845241e713884288ab11543db48bd8f461e9c5c1840d0f751f0622784410f4e218c3e0445590ce0bec22a8866916b22d445e47f78fee389c40448b5888a22d2456c33906763aa222ac8ad05fa2a9422a48ad918621cc4008907110e14f41c480ab05f2209c34788ac920f19a467248ad85fa223a406c80d08961144456480d9022110c40648a1920e114c22888a0920f201c226881091e704141f2445988b2218a461c5590672030c66048bf8412118244fc54d06f9218e0a68dfc88c311846d98dd68d43179435086450b221cc465f41bd837a2dc2283c4d90a0d140e4fb83908917111424545018a02140c32047db821e0aec71247d9894639e224bc54f092d1df63148cf48a0f34542608507198905fe26c858302fd1cce4ad89ed14a22b6c52b4729828e06fc0d380d301220462234c2f30a6910ae21584688e4714042838d8c8e43230c4cb89a08e3737ec284871a842b08542a98d8c8e37147c1274551993215445fc84c517ed1c5e01a83408e23198409746bf874e11aa03cc50700f11a1602080648cff02e40598362892f196c2b9420d8c5218dc2b9407986b6086403c8252811b00d4034808d0cfe1a1435f8703041a125c1a0470f870e039224cc0b704a508ce283823309311c263308d628e0f170c5a446bd89ba029235bc217017a2a9a354c38918cd19be2bc80d91aa102be48980af121519ae32581430896376a331c5bf04c60ab2312c66914e5188e29d82408c4307e42b9461b842e01e470945058ca6250c1c58dd489a31344282461190ce218c016425b8fb61f64016412b825606cc6ee40db81b6096a2e7c6370b320aaa2c0c4b9095614da297c3651049117622e8e608a5b0afc4834519925a0af44fd4505806608a4296449186d60dea22ec4b9095614ba22ac4b7095214ba219c975131e0b04478425583ba0952216c31d0cce153c32044018636047459085bd05510fee0d981b7117d0f6e15881ef18010f664a38a1308a228321d1c22d11e50e860ea80690cdd074e0e98ef2871f1bf43ac8e8686f73b2419b4043808639fa1aec57907410d5622881af1acd0d2e4a18cf119e50786223878a831311246f44187831e33d20c1c7330e5104be69d8572800711e4001812f08ea1adc23b83ff147505f61398cd080071adc205834b06aa1adc097800302fa07040868625029a1604313843b0b52129467c828902ed05f61a583550d6e37d409780030b16188c23c817d030e186c0c1865d092607144a2890b13fa275c0f08a0483071adc09780030b16188423c818302fa186c23b818886ab1adc09784010a090d2e35b812f0006162c3108479030605f430d847708aa116422b818987fe105451f8955146608e448d415182a206220c6c03d16b105fe330865b0b5104be097847708e605fc50b80030bb628a4311817d030e186c354417f82fe0eec1fd83d882ff05fc097848f1be60d74248866b0cba198c1a5862f0c4e000c1ff8477143628240c68707029a14641ed8c9111f205dc00a80b9060a027a0c6c477082a1c220bfc12f031a19ac0bf835507fe1c820c6c12f06aa05fc23a847308ee2964157862b0c520ff4203818d124a369c1c7417f86aa000c311847502fa061c30d847708e60dec0bf8a5886f70d5423b812f0cce11d41ff8a5b0cd627c41d1865d0b8e0d2c001858b08160dec2d4826d09b22cd21d1c0030b16188c0be861b0ac2173a1aac12f06aa11d423b847314b2198c52e435587fe04bc001847508e6176c531434b825e18ac31480030b1616142c1834b06aa198c335818d06f718a4311847502fa186c23b89f114ba3a2c23b847513e20abc38d82b51b5a270a1aac473069611d409786290c56000c2c18477031a29621a5c12f0c4e18ac0018583069610e40cc8382869711dc239834b142e123c097434b825e000c2c1862b0c5206361a58382825f10b40978003031a0f741aa418d88ea10b4239837b031a04bc1fe8a4e86f715fc0c683a303320dec219863107ea10e21d1c3a30c66))) (q (ReplayFast.packedGroup 6 0xeac20a888710f6257422f872d1c6508e605c8339067608e4445839b097612a405685a906720cec6458c9510fe0e5c43983ab10f5078605c80ad06720cec4aa8854838b12ec25480ad0b52222c19c81c50736323a0e2c0b906720cec11c84bb095202b42d4833b06720f8c65281e110fe0e5c0e241e1897612a405685a906720f8c19d8ca5077a11940f043718b620dc21f1c88b07371644447439981720ce419d82398a4221520f0c3390676323465183c3194d066e19c8ca083131054083418381720bcc18388208173222c11c86450bce12ec25480ad031216a4188833b033602e422c887710fe164423a84470306389c43d85af0fd2078439886e9091e1e0c22f874f0bf6221c29d85130ad5060e05688770472066c05c888b08b221fc42185b1030621ec20184470c8a257415d85d10eea1db45b740b9817220020cdc3990172222c11c8811015a201c2c888a10c8a179c0cd8eb90bfa05e60bc8a38833702e44458239102202b4403819b08aa1fcc48782090fe10e66056888b047221dc441819b0ef90dc615d87e08337179c0dd8eb883070e6c0c181e08173055425d84a9015a06242d4888b0056006419d819b017211b411c85e710fe21dc1f1860d0d42041c201887a8473062444740b9831202e42f3888e8337223c229887681730dc40aa802700320ce419d819b017216ac3188637087a10d40cc843f047233042c980a30862062444580ad111e21dc43988870c8a164423c892d198d066e19c833b0c4e123c21a40b986e20624188888b015a0ce419d819b1bfa10f421f8633047202e4447887710e619142c8847913f217f4103876d1b1a20dc2a384630ea2389c1cc4431847615c211cc141015a0624445802b0042009c00c888f10ee1edc3228591035608e420a825a833712ec25480ad031216a4445819b111e21dc22985911905066e19d819707f2066c23e843f0862190429d84638312222c056888f10ee21ec322859108ee381a1b8c189015a0dc42f1846287c7222c05683e288c702b40c4888b07c7220c43b81af1d72223a0c4c189067616b4013801907c60c1c05143e387c606242c985d287c7118c19d81890b5a1e9c48d88110372222c32788ad087e35943a386f50c9e0f8a231c1891236222c20f88830f6e193c69b87470dea0f8e17e88a3121d07161ff887a831321fc1f1865d021a06246fa8493121e07144458651015a00ac0108027003221dc4008db104b506261f1810d10fe05142f5865d111610fc0c4841f110e200444f8873116a20dc2a380b108c6243c1808613104e082416e86e50d92188c2b84463828a17ac23a8311005600840138019067619440d6846310f6389c2018843159a096a231c6510f161cdc37a8326883f02b443b4189815a21dc1f1810d10020f8c43f888b083e1154326843f028a17ac23a831100560084013801906720cec496883708be1ba43c5818910f6255c71383ab04b6210c43981a91a31117e326833b125a1d3c22dc5af0b62241c43d441f887e0f8c43f85eb0056008401380191b2e1bcc35386e91a8e062407a895704b50f8e43f8883121602b41f8888b067621dc2ab887b1c4e0f8c42143f1888221da1f1c2b506910e6e1cb83f0873316c4421437186720cec21e8ea108690d7e19c833b17a62f541b58bd0815b02b4445432f855e33d2192c1b5153902b61fe80ac827f13243a484e30d6102b643d840f015902e619c80b8815b257409f80ad08b621fa094c2c115d902b609f80ad0d3a1bbc19781290ca206cc19240ad815a04fc2d3811106760cbc09484ef01de0f9422f88828253242c09f40ad827e044423180ad123a04a471282fd0f0d04a60da864f022211dc34c869d0e4e1cfc7198e3509122aec270841f073220141b886aa815b118c09f81b50c9e044423b80ad01de04a455d839b0286122a094c1290afe1e9a094c1b50c9e0444270873f0d3a0cbc09440ad836a193c2d3811108ee0cec1f2843f09121cfc3958e35073602b41af8339014e0dc41bf887287371cec3d38399073619f405580a9100a230c3f9439b828a0bcc3fd4399861e0c5422a87f2815b06d42d3833b07ca10fc244873f0e5638cc1cd83990c9e0444056835f9ba60c3c188831508aa243c1738832815b06d42d3833b07ca10fc244873f0e5638d42f989250f2a02b4197c2c1121502b602581b5022216bc1dd832f06be0f8c5a780f3098e1c2c05685968e17131c385871288b7116c4564463827e118c19d85a711e511ce23987a28b1714fc29e87d111861f721afc33b0c9e06d45aa81290b161a741f2873f06bd15fe1c583870afe204a40bcc1917c60894624450583721412406cc1917c6088c5cd457f913e201220dc2bf15b504fe207813e86df11dc23a88a4827f04fc2058882827f2574447836f08a219240d78d650e761b8409f83390676106c2bf8455121e20dc43f852110aa34bc404c2f9104d15fe56d82c11115106e0aa84830676106c2bf80ef1c911fde19d88451c4e22422bfc4510c9206bc6b2873d03d63b3a239c91d0fb90dbe0158021004e006412d888b036a223c324813f090611cc19c833b102e1a6434e87270e7e2aec6b2843f07ca04143fb880d0a4237f421a857f0ff6065c31888051c860fe41b78e351011205e40b82c30676389c712811110f5205e3ed88428fc7148442f413f911e) (q (ReplayFast.packedGroup 6 0x1e7a22fc1ad089619ac1138dc288b706cc436445985ae1e0440644558c6615ca1cdc39b04420c242c0856e881306bc20444538a7e15a2218c4cf0e1910b626b8cea87f706ec1fd43af88f610b20a7c14f075d00ae03a802a883f000c58244098c921e42085c1d70215100e2c188f887e306a467043e385662b5a1d5cec317d50e6e182882487330bec41141f3828a07ca1cbc85102821ff20bcc5e70c9638f40bc8dc686e70e5c2288372872f202c221880e86e7112c45543718c96228c2fb87a486df1fe404487b08677007c00b833a862b020c18a43238ca602aa12ac53106c9029e41a81db03ba332405341158c96228a053c835022a2de4053832304aa1f1c1c3889a8647076c0ec80e4814f20d45bc80a703b2076c45b80e504ab029c41a8115064609543e14323814e20d408a838b0712225212dc6b51b0a09561c287b8849b0c8c2b241b1836e1aa208ac0c30ab20952053c83503be00a400f802503b6077400b8b791c7e37ec664824d0c6e14ec31980a70332362c172811506de367420a841310e2214c3da8885108221f412d888908f20c442f5814503621934566436f83b6009438d4115906a076c012871b106a38fc0ed81dd049a06443158493106a2de471f81db1bf6077412680a70c6e362c20581990c6610fc0ef81dd05ca21c43ff88530f6a210423c8141035604541ff8878822b077c0ee82e510a60c4443a84bd00520f9c08a8c910d5e10f439b878b10f90d7e25c84ab0a6607640ee850d06c90d2e0ec81dd06c90cee20a8064862b144c73042a78a563a0c73041878896256a0a9c2a7054a18a40c340ad82a602b2149c1af19c108e646f8a2883c300e468841d38bd200dc34941838b7213b20afc4e703a502b60ef81dd0be20b92013c1ad03561eca010c43d086e17b42374019804e006448781bb015a10340af891d004e00644878021062a0e14439401990120cec22a8d4d121e08e401381b50042194c2418125003202b40f0840d05260e141c581830222389434e873f1aca0bec45088bd123a0bf444e433b8472009c0da802100320c54656834b070a1bbc0f08cc3030508e6056833b0472104c3f2433b815a105c010858b015a103419d8473070a0c5448782fb05fa1f2c3f681af10cd0cee01080c7037214144d0815f804200641a4834b087e057a166c4d306850a4e0108019015a194c5568dbb0212044442382cd0171060e448891d0f79057e3e087ba80430dbc0c18019052607840108455121e057c19d87af04721ef43d587a3022a07bc34f415f82be1f1419dc0ad0673198466e402183c2008425881fd015a0d7c2e48d490472104c19d884b107207bc19c433b803206ec65686ef0d3a1b6419d88471b3e1f4a19dc019097612a425b84b1067612fc6b487d0867700646ec4339803202b419d889713ea1b1c34e86d91c36229c20485bb07f21f9408481b302590a4e0c1884d003202b40f08239082622a43f388b90b6a045471286990d3a1b5c377833905250dbe063835f847234a219cc1ef10761ce422a431580322a620c1c0ad0592060a189c6f10641060e44382391a5202b43848d4d0ade02e46938d2d076d00ae11782e2804f02b420988828033060c056802b0042009c00c841704b508e620b80ac8307060c15780ad12d631b20f0c4050159071632c8ec6815702ac1c3868b1ab1066e0448209172d060e0928d2882bf104c056410d861e050c74b40b98b7a0aaa056c0ad03c22002056c0b910aa00ac056815f024a00640aa8107030606d4445864f021a0ce419d852110ee119c07a844f17ae2f3420c83c31c4e290c4214183821a220a0afc10d02be02e4056802b0042009c00c833906762154441823904b614841f88407033607143db81e11002119c04e8baf0112060a0f0c0b910aa0bdc0af41c580420064015802700c6096a086c3ff02be04340cd81c510e6105440080ad10ee00ac01080270032096c08380f506bd07160af8239021a20040a1819b10f6246c1b7888b0056008401380190672230c728837f106e1edc05383150356105412d81110e5d066e05681c510ed057e447815f083e111c11c415f862612ec25480ad0b52057c20f888b0b222dd40cd81e119360dcc3228479067617f43c1845b0e990c4e2f2823981720ce419d88550a4221fa0f0c339067607841d5887283c3107c445839b083e057c25d84a9015a16a419d8ca9038b0e6465741898b1e1634537415f815a21dc0af81e111160e6c0af8239097612a405685a903120c4c19d81c519550c4e05c80ad06720cec40d88a10fc5071611c815f097612a405685a90056006419d83bd192e041c19d8135192d062625d84a9015a16a401580190676071418983bd0312325a189c02b00320cec65583cb03122f620e2c0ad0056006419d83c907860f3c0c48bd682bf08e40e284bb095202b42d4833906760c4c1f1815f0382124c315837d10e60dac64e83bd193d057e4418313111e0f8c43181c5097612a405685a911160ce419d844d193e32ac1b58371113e39441d5815f07161eda1b8c371072e224a189c39906250dc644e88970fee22441b884070fb90c4e0e28003097612a405685a911160ce419d888f08ca21fc32285910bca10c41cb887b1c4e0eac201884310e6257418985b105760db43b944318006222c19c833b193a2e041b58873113e) (ReplayFast.packedGroup 6 0x29c3dc87c901fe1ecc181830105da1e943d487b1035e08246eb86cb0e862cc207fc0cb0f921ee406280a7019a14fc12d8e0d0376319c37986eb0de21c5435187631c6e375c2298351098a0f4c3d282a7088a1ec472982090e0a1b02065c0cd018a032c6ca80a70f6605843d285f50e821d8c3c984770f51032e06680c5014e14fc0dc80cb1aea03fc05381b9197a17d207fc51501fe06e419140ff900621a417f882881973654062c18101fe029c06580a9019a031429f85650ffa20644578e410a2614540418e610fdd060607f80cd018a07cc17f82eb104a029c446818110a507ce2ae81f31d0611720f9c55d03b212ac01284b903ba005c04d82550fdd03fe05380cb019a031411f855d0ab612f40148291062e0c0c18082ed0cbe203c40187ef0ff211ec0f98209101603fc2f6845706a2190421a83f508163242148c0cb018a1ffc2f980a70152033429f81d903ba0c2c2b488af1c82144c041852e8197031406680cb0f49058605382ff05d614c43d440cb8aba0c141af87a8818b029c11f80cd0aba156c29f8025003e03140b080cb0f721f0c3d882e90f520bd43e48647091a050405380b108f2077c0ed80270f660c9c37986eb0d861a8c7218109048616ac14882ad0f590bd618387a885d3050423d80a70a7e060410487c901fe375c32e83510d8a1a8c37186eb0ebe0b746cb86170bc617ac3d985670f7e0c5c0e5851308ae10d4320861507ea100a065c161019a06ac06582e901121492174c2e91049032e066816105d20bd40d580a701520c5406586870d46342c17e88230412214218ac08910490bd605380a90caa143c41242e985f200a400f8025002e184406680a7015214fc45783151c8105860b082f311190a9e0aa80a703b200940ee80170f920bd4176809b0f521ecc491878882c302b406682a705de0582153c0a7019a14fc054868f05de20920b0c647014e1efc3d485e5089614543b08792819b0cec2b280cd02c20a9c177885a854f0a9c17482f905de2142174cd8508a2111442980ad05ea22ca153c7f9091e02b417488190ffa0dcc6c24161854e03342b2833b02c222043ff81b9014e11842af80891b9e14e43a086f10bea383443788510bde2b62230c44508c236144114161854e03342b2833b014e1564416885b101e022405682ed0356373c45588bb0d12050c1b981eb02c115660128565002e026c15380cd03b207740dc85590fde1fe405682ed1016206449187de8ab306e405385590abe02246e785390e8217d42bf82fd10b915fe05682ed1165157e40f80ad1055156623082e7103d11860dc80a701121a946e742a7819a159419d87a50f861ec405687bf088a0b9c6c287b2819b0cec23080cd0f8612342af40cd88c20be42b881b9014e02a423082210aca0a9c2ac8e0d0de61a340664559839e1ff43ce8558854f11842b282a7110915c619d88808ab33744437448d863e11da230c0250aca005c04d833b014e1234230857f0ab220b4407820913aa34ba2acc0a7039e156410487ef0f3237422acc0a71bae15c4365448d8aca0cec05387a50f721f0c3d481af028208246eb86cb0d8a1d0c3718dbf0c2e1232230c5650676029c2308895105a203c10481ab0112375c6d98dce88c3029c05480250aca005c04d855908c2200c43488290cae143a230c4611b2a208a230c0a7041211846eb80890d4623743fe4559814e0bf42bf88190ab220c22bfc0a703ba200c0cd88288acb0bec2b245718c923ab22b2c33b0aca1f0c2afcd950f650f4e05382f706160f4c3d887a90abe1efa2b2c0a70aca15a46ca88bb112a0bdc185885b105a082407f8dd706a21b141e986e31b5222aa2b4c0a710d221bc17b830b10a2208c10480ff1bae0d4436283d30dc636a44354565910206e43248565015621a22b2c0a71c1a1bcc34686f68ab3022445f45578052007c01280170c210d2e2c0834b104914c60c087b08a4b029c6e78db50d1a21743b387928a1f02246d540fb80fe143c10d40c1818200b2000c001001603ea28dc6370c56178200cc0190e21143600c87288a0f00642834505803214920c6c0190319054600c8150825f006409744fd803224a20a3c019028d13be00c85b689db0064738449f8032127a273c01909f902d600c80b489c3006471844d7803233b2263c0191a29025e00c80968233006408c41178032045a016c0190059130600c84c08103164c04044bf82222c8a25dc5f90a3512de0ec8be5096e07645fa84a103b60edc1e784ba8943128425444bb84fa2ec2254c1d903b60edc25d827d095112ee0ec81db076e09f45d944a1896e07640ed80a703be073c0ee84a103de2f746078bff17fa304c6028c030af60ccc0a4820b027d12860ec84b703be12fc2508bf117c22fd425d8be4897f077c0ed8c0f17fe304c60184bb92b234cc3a444a18966076425b8cef014e077c0e781f1040230dc6438c6118ae15ec4ac833302921b4410584a0896f07640ed827f076d12ce0ed81dd096330841008bfc89532ec41008bc4891f0bd418587f8806f00dc2bd86b88917035c2bd8e9888ef0be43d9447385fa20c2236c467060e213c23287ea88cf12f425584b9096620743e6846583be0b1e0ed82c71a71117e0538209107a119417880ad05ce1fd4424845f107d119641e82f3109d01b606b857b00d9118e3cb879d0cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc316819508fa03dc04d8445035e2884488865302622cc415787470dea365c67a89dc821b03240868141020a056623d847d0272287c515844714190506184810c827304e42268441144904e65098443141504c60888324822b249c488410d819203bc23d847d015a02a44a6894f01ee043420788e4821b11ec4a6865306ce044419281311b2a2502064c43f0c6a18b40ca819d08fa03240bb80ad0202043407b8115129e14f409c86150a26050447281b51ae9050631a81010c5a10fc056853d0ca604e430a851308fa252c04d80a908e20504633894105da24fc18885eb08221ddc4a84141820206ec17e8940827304042d380a8826318b40ca832e822b10fc0ce8195019205dc08080a90b4e10fc0ce8195019205dc056847d021a1114510853d152a056407b81010c6a18b430a851318ce0bf44ee410d952a10fc0ce8195019205dc23d894d02b629fa080c47b08fa03fe0658a2b143e112c4a640cb8202254c221894a81932a54064843f08f6032c07f810d1a022c62086c47b08fa10fc06480cb01fe344c23e81010902043422189ff12960e1417d8d9513b904362408a0712a60e1417d8d9513c904062228451144903fe31a862d02e61852065c0ff0192032c584847d083a28844c48101144a145458c4101887e18d431685a70c29032e07f847d01962c2207fc47d090233ec58040c98a6a0c2406440cb883a0f0450540c98152032421f8e9b08fa11fc0658dfe81ef0e144a78445144102a623e80a9019b03342278674819b252c2208946819712d425385328193183c29a40ad88f611f424089ff140211144a240a988f6253423d8ea71419026e1bc8366810f0afc279824c810b09fc0be407b8026006c03d8065027204c2036c38707122942013c03d1bc100962d0859b0981005e15786250f01001606c83c5073d000e05387b5004e077c0ec81db0192000c17c82ef060a21743cd88510ff2192c2fb86eb0d46001441e83db03de09fc13e8bff17ba1e146098bb309aa15142a1806c800b077c0ed870708ca215c3ea8111057a2b82001c0c90f6a076401281db03ba005c0018085003e001417382fb0faa1fe404d836f059e37e45c981ff1019007e0ec81dd09662f7a002c027000a020c1a540058006007c053820b010a0324013808701520014056401f814e077c00f81db002e2ffc0f7824108bd02b604280030192029c0ec802503b6077400b80ad013605bc1788bb30faa07bc232845e815b2e3c5c98b8d03fe09f440640a9810a000c06481d9004a076c0ee801701520bc404d8b8f17262e9c0ff827f101902a605381db10a21f54232883d07b607bc13f8c12800b035c05381d9004a073c0ed80170af6097436986d50d2a02a404d817502aa03dc00281e3079a2fba054cb8f172607940f886b2810f1e6c3d080ad05e2118a042c01f002e0332001c0c9014e1ed4054802700060da40ef81dd0f3220c440f855f05e20b9c23a87ef0356208c335844b0286192c1b8810d010a021c4cb86f30dda1ba43b684271ad6061c33d83c70af2305c08586908193077405387b501920094065801702aa026c0cd802705b20c3400f81db01fe07bc03282cf05aa300415c882e81ff077405387b501920094065801702aa026c0cd801f0281033609280648193032c053801f03b2076c0ee8017019203341048bfd17be07bc0ff806518321194167883e819b03343f740c98f6a032c05380a9036e03fc04180c90a721a3437881b9022a058207fc0cb004e0b6418f830d014e077c00f81d903b6077400b80ff17fa2ffc5ee820900ca0494080846717660f6c12b827f03a6304a07fc0cb014e007c0ec81dd002e07bc07f8bdf04120506032812508cd03fe05381ef0f6a06dc0658027003e005c0ff83210dd61b8403282d9063e0c3405381d903ba0494232810108ce213c10489231b5205e4424843f0379032e18287ff01fe1ed417c83050356032c73085130282179c6e384510ae10506013888c81970c147414027860e009c053801f03b6077400b82f306121fbc3fc820917fa07bc12087f4804f076401281db002e055418382fd05e6026c01380cb02820e5c3d8881f06de07cc6fc8b930a7207fc18940cb814e007c0ed81dd002e0c1c17981810f521ec41048bfd019609062328064830317cc18382fd05e60604346802502aa005c04d80a703ba07cc0cd8307104907ce05380a90f1e207a0c0c02502aa005c04d80a703b2076c37981f3015205846fc808903022e4c42881ff064105860b0868106420ac423641f38de61b9c05387a90f661ec46bf8dbe8373082405486cb0de606e20d5c1b703561ff20dcc2410c32228a0c0c0a704121b2c37382410c3e36fa0b0c473104503fe17c8556819b0c141cc40cb814e07bc3d640c5821e116a001c0ff00060bcc183830910e2009400b8029003e209442986110f6a03141c381b7014e032c10486170ca2375c36286e31b7e050440784131029000e07f800305e20c1444688710f6a00a400f8025002e18444298825036e192c065400381fe21c43ff888d0f6a03341778557018a000c32583710de61bac35181ab014e151c0ef81db10a6050472189d30d8616ac6ef8840819b009406640ff85f20bf401282fb019b005c04d834a8197029c1048e0f064d031606680cb018a06e40538cbd1661032e06580cd018a) (ReplayFast.packedGroup 6 0x307c1128c8081e72e7c5f58223183903c63348b4481db13342fc875b0975036e08e80ec801f17ac0d784890e761cc43b883350286109439e81eb0dc21cfc36c83110c9e108c24282dd05b615f403580f301e2042c72589010e4a003c36a8e2b01b5012e26980350af60ccc06b83cf199e049c0a586f90dfe06a468281570d9e1d744ac825d0b2e043c2f386450bfe378c3b683a100961ab20acc0410d79052e1e787351a1a0b3209bc13702962f641e48bca82970ef41df8bce826f3b4c5ed40c38186343a098c64f16561dec3ed41158bce0d52000c0011bc1009e000802680f7000403d411380021402086c0010a190406000861a81f3000420040f78002388a074c0010295037e00084d681b3000407440c9800234f2041c0011a350136000874a8093000406f400980021902002c1a700030004089800100922c3c002813114ea0d4c1f980f91519001653f800515f203e401d804d00922c3c00480c8809b000454a400580022be400284cf09a601345478d2d155501360248b0f02e20134696828b171501360248b0f159e3b5c56840059db200040418af900922c3c54a827915860cf437c86ff0ce21c143ae8afd01f20dac56880050b2a00262e38280800b127424d835900120d32000caf900722c5c6f686fd0eb200041a88ec51d5e3b640268203040203641e7800481b32be4264808301b203dc0568b8b166e0a0c56740f794f22a041418a8c81b30f5c5718283155d01360008ed91d5e0d440418af900722c5c6f686fd0eb2132407c804d17162a341eb80ad8ac2335a026cb1704d6001457c8039162e37b437f875d0b9a23642bc80ac800b000476c8eaf1d8a2be401c8b171bda1bf43ac8005015a0134092813d024e043459940ad80023abc0418af900722c5c6f686fb0ce6132409b84f51be215842bd8100809b2be42648049161e171c2798d2107a22a245738cd716fd0016000835115f200e458b8ded0dfe1d7438186970df21c7c26480d90af233341ae8edb121200140d4842702223662000cb0115fa000402680ad0c7a18b4041856b09020f82056c08315f200e458b8ded0df219c409b856109e62b3c57e80f906d62e2c1a68df1001212741bd404d8002010431e862d010615ac57c8039162e37b437e87590df619cc26481370662120458c85610e8a13e428b84f50442029426e8b1d15fa06241b5889880032c04000800b846e0ec2000c001162e02b4535808315f200e458b8ded0df61c6437f875d0df21c1433884c9026e2bf407c826b06d62b441a680f70012002c026804b1be2165c1ab810509e6250c1c6400181062be401c8b171bda1c0c34b86f90e0a19c409b820504022bf4135836b069a0024005804d009600041ab81050352050c2388a6d1bed03f66f28cce81072be40248b0f01fa171c206811516e6083c1a98ec116ee020c5514115822a03e45bb411581fa171c57c83c30af237c4682827900762b1207ecaf9162e13245a88a7100922c3c23d847f08e20a045518039022a049420c83bb07ba0f441a18b7716e61be438186ff0af20364338871f0d2e1d741cf835d01fa236476d83eb028606a409686990e6219f4213804b06ea1c4a0a2c0351a0905066e48ee282630eec0984083810637c2098c0491d962c3a08ac049161e24245b9820f1d822ddc0938b24819311fc23e8b1d022a15ec2bc80c8824f134c6a9411595f2341458e410d9d822c7a082c03901fa343419f410380661ae207bc5790af603dc564410188fe11f45948eb316fd03de7608ab88193032457740ad84022ada054c2bf138101b60368a348137231c044c38713cd020e2bb85790af63474593404980920c1c18281008093068423d863908fa02b404d898b143e020c1ca8ec101520414179830905fa169c04489d1129a277c02482af02060aa451489bd08220acc4894049835a11ec23e8a1f0bd60c443168639009228a42f0847b08fa287c2408a0108fe285c23882d31226044407b8320809306b423d847d143e17ac1888481140211fc50b84710b5e194402486f30dd61ba4370874d085236a416e836d06ee26b4103850f1b0e2332082c09b08f602a40418ec1072a11f450f810114560bec17889df13a2051408281268207068423d8639055e0ad40814105861e11ec23e8a1f0bca1204500847f142e06842388639022206cc07b877f055e0acc081c2a9137903de37786f30e561ba40c583ef06ea10a2054c0a906120562041c0f7013611ec23e8a1f131611fc50b81a10c72022418482fd015225344ef810501de040c13e82710106244c15481110d360acc4de410581ee10fc18480a90b4e0f9207bc09b08f611f450f843f034206540ce8639090204040ac810505f605dc4ef8cfb07ca09cc2d1827f14520aa44de82b504ea2cca064ceb3161102260a18145129a0bdc4e84083834a11ec0ca80830112034c466409b81ee026c23e80c91256044408082fd12fa39944a040f7819211f40868309022a0bec15e80f6821b04c4184847d021a10340ac413185f60324098864f08fa0c2475e8b61022904c623e830901ed0326207847d019202a2086ca23146103de4ee844313c903261848138815b04340aa80a9081e043406480ef08f611f40568a1f144e244c0a181a901ee277c6cb86f30d4e044c0ae40f7821a055417e8100815b04340aa80ad0192)) (q (ReplayFast.packedGroup 6 0x352405d805901d20d6a12ec661001e07fc3848573080a1534174408b801e022c0ffc2bd056223b2045c31f001e022c45a84130595022e045825d069207fc00782ff07fa23c44b68ae083ff003c0ff425d801e23d44d1896f07c607b40f78d4912c9022e206800f011623d4062896e81170e6c1a48cad087e1bac3518661001e1c242b9856f0c7e152c2a6825d0116037413e876e85eb24e44978d6912610ba61748965133e25bc4ca81ef05ea386a174ccad0dd61a8c4b0898305d225a217fc6510c96269a06ec963132603744fa42f780660502165c96112ea263c4b482cb11e10bd61d689f484bb15242a580250a35095612a81ab04b90a4624581e684bb269447a89a3133237ac49d425592f625fc47789810c3a25e20f1c9a512f623d44cc81e31a8a0bc449d41ff96d626120f1c9a512f625944cf896f12e6192c0f786de829f23c44c3811111e2116c4ba400f844215bc1d8800e8117175c045411986360464016800501ce0ab2065c02d1d46053a017c0f305aa00bc5ef8be705222fa2007c0cb0672003a0e7c0c511fe078c4e241399766300c6f88c128197032c110856f03e60d142c0800f0cc2358c0f88add0ae600640dd85cb082605bc12e854d081a1364157876f1cde10ec506813902e506ee330820d003213642f0408b82260092017c201005e088c0458ba8805f30a40178c2682e728341a489d8819303240b940cb844215bc0f9800f0cc2358c1a285810aba07c4106857304aa006408984d90bc2104c202805f081a164c1108581018e09f40dd80f3059a00740aa81bf01a619fc05a81ff01aa032a0ddc593068a36f45b38e110376008c0e782db0ede033475589d885d307bc4fa40cd819a287c506844912990b6e21d843d07a2324216cc42d0ced09664dd88fb1366078e088845a82530444094419b8a9e16620aec4ed005a036427340cb820a0f3c5d38bf504463092035c41f173e31445818c7718ba2efc0258c32801f088403580cf15ba003c065806b019e088456e800f0ae618bc0ae40cb8c7e0572007c06b00b6088456e81f1019e034401e856f04b218ac31f854f000a003c0f98581021a15540cd825f03c5003e2b782590a920884035854d1cde07cc29b84d901a22b74067863f000a152c315805b03e2032c53982e705f609f474d812303960f9c3ab83fd07ee0d1c48689cf1416251c1ec8a0d001e284212cc06b00b6088456e81f1019e034401e856f1b8a15cc317865b000a160473d80cb01c30464086851d061a097c0cd40cb802e347c16b80e080d7018c0358d270a9e166431b81d30ade01ac2a482210a9e017c0f9853709b2130c2c086330c56144c2ae80c704b229cc0b080b516ce19fc17d826704fa03cc166841f03fe00e41a086fb0e320e441c98c6509060e9c35f80cb161630d45d0804b18bd0966035854b05d101ae2b7820d1a4e37142b9865b00c60b6c26c84a50986017c02d82211cf6160433382550aba031c2e482e9051e074c6d18d87016e2a8408681cf061a0b6416f821309c200b413e80d50ede0bac12c833d173a31346278bb9006201aa12cc6f90df61b3c38c8259072230bc1b58c3085db284c4ec89471422106c50642eb973e314463b8bbf18661de463842e99a3e0b5c1db42dd827a0eda16dc2211cf614dc75287231b460b3a16acc07180a0a445fe42d3983231046008c3f00de30f2167c1d308b10b365ce8be50446306a0ffcbbd17760a445da416f82de07fa134c2ab04d20ab2165c1ef07c5022e0458bac85771c5c27183ec856b065c00e8091012a045e08c811705ad07fe13881fe83ab075427d813e8567128c25785a881172e540178baa80d701ac1b58391140a281c4eb8a010e3a106c04542a78a06340a148c36b072229dc6f7428b80ee10bc1b0402f87d20dac017406f89fe01bc1b5875307d10a063bc804a82bf0ccc0af42798b86048415582690e0d09d613d826f023d09ae137827b05510956110831904a909760ba86130039096e27f849084af196c293812e84ab2b7c70b8a7a844f306462482271735093610682a88493068c6d642419c0a15d200ec01d061908ce12f830c841f01d45748e4c84172acc06c42098c62082208ac5cd057627244e5893d022a26c2104c5110345081e07b80a283370c6c0cb819f1a4e04342e581fe8037006c0cd41ff85ca0c320f9c65b000e15ca0f8c62708a907ae13781e599fa128c08f41a58c0a06920f1c007061901ee18e8553049201ec10e4011803600420e5c1cb07fe05ca0eec19f03a73be415541cf861a11bc23583d10a4107162de82c9038906f62a7823f014e0c7433084ef001106ee17881bf0466034a0dcc08303f906de0e682d7053200120d9c3cb026d06be09b83cf192d007613382e48023004400e41ad870e275a0d5c0cb0691068625681a08353234c1c288d6834f036464841a58c1600220d1c5c10b7e13020d0c4b50b89067603c824e8337008c09141958c061824004418b8bb2177c004418988d20d6a0c3c4db0e4614da09fc3cf0af604fa0c0c4eb0595051e0fe81470232001200ec01d09f905f631886270bc100be017839082f314cc24b853682e7048c002417189b235820b0c1c701a50576099813b0009055e5fa8cb31911050e6a08c74801b003435d411d82a210e2087c1930346034a006c0310d2a1a0c006410b97de) (q (ReplayFast.packedGroup 6 0x38441ad824505be34d4283828c8163262c460897513060e1c54c406f9492030c0fd83b6804f239c1618e02802315bc11d8010803305b40b38026802300643308573002217745a0856f00320044206852b0bba101420982c9055e0c1405880e080330be400c403f97ce2f740378be88033003c008820d00320b5c157856f0a5214ac110800305de0c1413f803f016a199c20589a9025e066c33180bb021203a422d890d1232164448b40e993c627942c889d8816b0c14295800f016a0ff4055c0ab0a1628c43248a28815723a40d7811113ae02ac462403f8aba15344d4857311d2190c05a83fd035e04444f189cd12822794432886101d216cc244401985ae004c0018041136e045c13440118ade08dc007820d0ade14a40018011025a166c00c401185f215bc294852b002203ac752815c802300442b780eb001e004c7518a4900ca00fc2a685730c8626a4687819f0a56144c1778305076e39141268273035500462b785290a56153c0088ea5049d00462a785730c8637142b7852303e214a40de820d075e14ac289801101d60c140da415d97c62e6c61d8c3d1882306461f806904b500460d98d73033e003c2a7801100ca00fc00a85730ade148c294820d07fa0fe40bf815d1a3e12bc59f415d99a207d43e740138026341a091cbb1178e08a45c640cb97ca313c62c84d1173902a601e8e8500c902065cd8c41187630f46248431187d01be0378bde806f02a44da82b913dd00a662d8c2d17ca00dc5dc400f83e6003c2b7823b010222d44d4854b1b4638ec2b7805f001e14a42a681f100b6199c24a80b3024600a41db81d9025e0c140658e88824702044d488b50392152c6d1805f041a016c00b411999d20572041cabf023102062b7800f0476048c04185bd0cc202042b98d2703360ab2041c083001e08ec2b740e993ca11444a040838106003c07485290a46048c04082c7027a0922074c083024602042b6813d1b59020e0408123001e072c2b78d27041a26bc0f882a9055a066c6e283050636368c0418643055e144c07441b585de06d2074c2ef016a0ff40da40b581d202c605883490169072e0078d87036715bc4d785291d49061e1e081b3192902062b7800f0476018c00785290246077c29181a3030e020409685850031020600782311b0e061c31285290246077c29181a30a56144c18d805b00be349c0f885cf0012190c27082ef04e209cc18280b3010203ac0d5c1ab036b06bc08889e5128210244e641118692044470f41af942e277c5b089128357389c1fe842b0ede0bb2088ccad15c21bcc0888743143a286c1498948830f048c14b8295001e14a40ef85230346074a073c0e70009057648182b111f5054615e82b111f904b633085e0824715bc0078237001e00a41db8e450462361a014c1f3005103a648980e913bd02ee6438bf50402304a014c029027a104c05d402980c600a2050c5e7014103a6515894d1a8a2832050c64b014100a600782f90176003c20684050bba00a4070c2af04fa0c1423789df039e1dbc48f40bb8176003a014c00f060e00a206ecc97035e324c09b40b1890602c2014c13d001e00a405dc2f905ad02c61ec844d089e254a014c00f00520abc20680b105f202d64f28903128227643248d5e81630c140074029855e177420684050ade016c02f8029037e195c1a484831c3e0f646af8e20805319842b9800f0a5200a4058888d1ab621d2058c5730a9a18fc007852903e20c1409781ab0f1a032a014c63f033e048c00d802902b9016618d80d3021a081a007c06303e6003a00bcd2701a60ab405981df04c200b2007c00f0c56005c2aa80b11a4e017c007854f0b3218cc31b805901d102c6007854f0b3218dc0e98016812b024404a802c80b301646a4801703a6083c56e82b507360072007c56f1cf6003a045c06905ed003e00789a91b8a02c402c8433002e022c02f805b0636368c05b810d1b0e37141868213005a15bc39185730c8637140f889a9001e172455083a704aa0ff405a897b11ea2d844cf40b5835625d2058c823106212846ad882c811715bc6e2805f00b608340f880170636074c0cf80e11a4d016600b87090cc215cc2cc82c901d1005e2b7820d0a26016418b866914e637146b1811304f6153431082e701ca017c10c80171c7619a417d862100b60bf418b800f0aba031c2c08e8902a2022c05a81ca8117008c75182d512c207bc4b440178cd229cc05d827d05f60b9c13f854d05fa005c00780b101160ff406e40b1934625bc4d2899512ca25cc2d88645016207bc2f386cc81bb23c449a81b5131e25b4096869d0e7e0fc44c8408b88de1dbc4cc899d126e10244b840598176022c00788ef12ce0b5c4bf818701d226040f680591c56172449986dd0db625dc3a186c907e227d44bd88b512bd02ee330857301ba03a46a482d108261534007853b011623bc4af896712f625dc20681b503de02c40038979048626046c48b3a8117022c18f80bb05ae061e32d84970c4203a2045c00f03fe0c7c04582d703c6003c2b7818704bb2f8c72c8c3a83c70c7c00782cb0117104c04540dd8cc2358c310408b8116003c384840d080a0c7c33085730a9a14ec47481ff06421bbc37581e30db21a8c32b834905ea03746af88e081d315bc1d883b680b3016c0fb80590add02ee209825c80b339ec0df8d87016e) (ReplayFast.packedGroup 6 0x40e00a800b080a103409680670442171c28d817d192205e40c189b71a6a0d1c118810302e215e45f68e5918a505f603382370aee04b4005840d00ce08842e3810302fa0c14692417d851a161c1a34179802a000c0058405081a104c033812d05f2088400e8505192205e426d822d136e1a1472782d30173014c05c811882f3022c0a583b71a6a0d1a0a5ca0d11960e2c50741459de2052a010c1730a3e0084066410382062e3c5fa814517c9040e72c8b9d0206316a096c067060e00743ec80670462002c1648d1f00ce08dc09640678762002c033859f038a19640bc817d009a0eda096c513025905e600580670b3e07140bc83b1083e144c09741798cb2391c02a81811a3e391408984a302f104be0c4826704fa06640c7812f171d063e5338201180a2ecc6098ad305022ffa096c27f04ce09f409641898336315a0b8cbf5184a2e9c62d82231cb1056e5d18bf10ac6065a079c0f30115042662b8c37190e04245e24141893e0e0a095c4c704a500c60958b9d00622ee2095ce59010d022e5f58e5918a1021e01a8b8e805f13cc390400b80160074017406b9c1605c42798a03070e289a017c2f91679002e005806b046208840178087018e03ac5cd8be3188e022c60c406b805e021c00e80eb0a6a001c309860906122e6c6238c451c7201aa03ccd1f076d01ae6208da100f2056c035408d929e27845138adb145d01e64a784f312a101be72c833d17ea2b945f0406b8472395c05784870255019e00e8534805f00bc033818e805f007413382d700ce1c1c13e827f055e021c29a814f000e184c1798079005e01ac5f7400d801a065a033c08705ae0c6c14d816d00aa076c13e826704fe007429a8e09060a39d46d1801d00be14d41108197018e08fc05b8e191b1a1254319806f00ce026c72c8bdf011a2e3a04dcb9d17722f94018814080df107c289802d1d461afc1d382eb00de08e42798d12810f021c009809b00820e8c4db8065008e03ac1698c47187630045cd8c3d1d46132438b84e506d2337a04dc087002600740c4400d813639642658b9d177231540ad800c81372e3c5d88be517de056c04d418981d60622043c27b010d067e1a38184833b31446198c7702122efa0cdcc0304022f920cccc3718ae2f145888ba318c20a046434185942213cc5074087810e063c0c2419798ae39645f8418f8a2609fc133827d046204b20c2c08705ae004c00e8535083e0abc289827f04ce09f430982f30e0e0d6c0a7806f00d700bc03582cd17ea2e3c3bc8be082ef248452a818f13d9021e04383ff081634d400a801d04fe05dc648834713b2284448681291411012e72c8ab117ea2e3c5d88be100962f9a043cd35003a021c05581119cea368a055ce19055e09fc182830701560ff4176846f0edd021e00e80871b46128c5494087803a14d416b829b06360abc70c80b1010e091c0ca408785ae0c6c157851301e606541848111015e08e429d845b0ca2021c0c2894f11d6233a0c4c1891875064672380551c8a02dc128418997c6396411081891019063e08b8a4c82ff315c0a48bf082ef12d42538e72802b00546914171919e13cc468416d800e06520aec98d09e6263a0a5c9d9141a282425f890c8273126c2728138825b04b45c78ab517ca04be5588be117ce2ec41408bf4825b04b462b8201180504b60178e58815b1314056411785822d82084c039029503a61e781e081c32de400140bb878e19ba050ccd309c1003604d8be5173a00340f3409b8292041406b8be080df2e8462a8c351906317c5858281178501ae5d88bb504462e3201fcd3101350076008800f002628dc2b780110762003c009801d1b8a15342a7819b1c3a142401f8413014100fe0078013003a37142a685090022153c70e819b0cd208342b78317022601bc1d8851301c237d4205843f0c2605c413e80bb04ce01ac01f802f021103860078013003a37142a685090022153c70e819b0ade0ec4050c0a10187262c460870f13050286079803f005f299c11184b0803b0074209800f0026007433085730a9a1424008854f1c3a066c29d806f055e15bc1d8855d080a02c407981110592096401789ab03de13c200ec06f03e20834007856f00060b5c06180a1003a038412b839d0816167433182631a7e1622070c011001e00744d4820d03e20ebc0098e1d00de0b5c18d856f0cce044c05083b1068a14dc26c80bb08160ffc07480e10213263c4c885911309038615782cf04fa04240c7819f08b62a0c1a3890c803b0284061806f055e08342b780110762003c009855d003a15342a78e1d016203cc16781110212116c0178eb71225007605080c300de0b5c0f8820d0ade00441d8800f0026144c2b9865b01c23844157801d06fa02c200ec2cf04fa099c0cb818f06fa0072070c24104be0672050c0c300de0b5c0f8856f00220ec400780130a2634d40cd8295135215cc32d8e7b1b460e040708d730332064400ec2e5055e02c4079801d02ee10fc08883fb1a6228ac05089d0822323140d689de81c30b5c18d800f06b6091417882e1036d030e0078011002615bc751806f0a9a15cc32d8e7b01860b5c10681dd1a1d030e0618da280df15bc00883b100de02d46e2406f8ade00441d8806f016b066c1db406f8ade00442b9865b1cf60d14330800f13520ec4009800300de03ac058880d076e)))) (q (q (ReplayFast.packedGroup 6 0xda461f8e6f18920edc2b08015044208ac7438c18802b004c01e804502b2029425380148067002c01e806500a20154029831b054a198c00283b704ee397c00ac015003200ca020c00b007a019402982d700aa198c20583fd1cbe002c01e806500a2014c18d8005077600540098019029a0ee41f2826d05062afc31b820d0706027c110801d181100ee06e8137079a061a01ac63b0c5e1782019c14d1bfd00be0c88a68803b00bc46488cf070e280a00bcc5117d631dc5798bbe801b05b429a400b806a0be40198041001a00d417d800b02b2005c2e3896b081a00ec00a89b7020e09bc03540178066010405284a302b2003401a832d062e002c00e804f00b629cc05f81c71a4e18a4173826f020207ec00b806f00be089a027c03505ce003401a8033008226dc027800b0196005405284a702b20cb400e806904ca017a035c0b718ae321c5e280e9186d017e0378ccb050a02da027c26f02a500ce006803505f60cb417e83170016007417c8033009e02ac2e380d3013601ac02f805b14e602fc0e381611a4e18a408080b301420d9408a88f681370b9c01a406b813602ac035815d1c321adc1b240ad9892311c6258c41188631142b080ec810f16f40504035806a171c006800b006600ec043800b001a00d42e380330076010403289b70171021e69381190b7a09aa01dcc49173630ec6208c47187a133c2b082ba8067013c055855101a602b401d8b9d00662f9201dc03b010d02b605883410df619cc10284f509c62f9a040c5c11b4500d6006800b01ae031c0758c49173630ec6208c47010200d468185610dfa0a9c3ac80ac81af003400580eb0195034e055809b0ac238b2065cc49173630ec6208c47010230f402780351a06138c02086f90dfa01943388759008e0d34056c0ad06d2147c60c40c38a5a146205bc20317fe300c5d980e9182502c61028be4815f31246208561188d0236119828c801b09ec006402f919a28041c48a26801b002c0068221005e0b44157801d060e0c1420980ab0062026c2b0808c801b00bc209800c80430084642407f8ac200861258bf2801b003413e827f04f600bc16882c90b8e002c20f809b00fe043c2c982af1c8a347c0c880b71c3212bc274840d080a062c06982e3037e008c648834700410036017800b003a004c00a827d04fe09ec16485c7083e003403f809b8286022a03fc27b015609fc677818900fe1d5438083370e2e2e3a03fc27d04fe04e413d8cef09ea1584097400d9c8e347c25784e9081a1014648818b068e0b8c1b280f3001a26641c5899a80f70574478893502fe03d45e2406f82ba263c478898b026225a2034c01300ca01442a0404b8ac200c65f98e5918b100361b2800c805f00bc13e826704fe09ec0058cef00de0c5c16282f905ce0ca47228069018e349c20f810106ca05c40c48031001a1dac0254069805e01bc17382f904f6002c00e8013042e030a025ce5900962e3c5f08bdf17622f9c5ee857b01ae01a427d815e80df00bc13e826704fe09ec157800b003a0b5c147809b015601ec0378221060a0bbc183807f011639a40598e51092a08e4279808c80df02ac07d8e5102ba050c091815701960f3c037840b07fa08e472b80af090e13cc08b8a1881370b5c147802f04fa099c13f827b0016004c04d807f8442087c01884f700fe02ac1988e5917ea2f845d88be703ae04fa04dc01305ae0a3c017827d04ce09fc13d82af00160074055807b0436387407d84ad06fa368c0588707020501ee1b28171006201fc1988e5917be2f845f98bb103aa2f9a037c1850fae2612017c02f017e0b5c147805f00b6038413e826704fe09ec0058cef00f608841088031005a035403f8e5900de2fd41e78bb080ff33bc62d8be5185a0a445dc407b805e02fc16b80b700be016c070831d04fa099c13f827b00160074693810d09be02ac70c807b042a068c0e981f5098215dc04d821300fe091c18685f3034a05743b782eb02ae0b64065409b84f6002c00e836502b901ee05b84951a4e164c05f82d701c20c7413e826704fe09ec01680db075235dc0958d8d03020b8c00486430cda057430581430ede08e472b80af030a13cc08b83a5143100be04d82f905ce0cac1628013063a09ec005801d005e0ffc06182e300f608740d0800881870d940ae815a805f35c4009801d005e0b8c02680c301fa0392017c36501e6056c01788d481571f5c0cb409b9c32107c13e826704fe09ec005801d0136088411e808b0156102c0cb851f030a032c3b58e5900962e3c5f3843117d102ae005827b04fe09f4055809b9c320abc00e809b01620ffc081c40b029e147c0a187d70246055c06583cf030902c600e80b1028603f603587d681373864157801d06ca03cc04d83ff029d026e46a802f032d019e0a889b5056e2432006c17f001a2e7460d8069013500360a48b8f17ea2f7c5d8803501fa39b2005c00b00ce167c00e800d021e17542ed81131cf9019e0338237025a0edc0068067025a002c28d801d04623634088400d80ce08dc006403f9766300c1e28c0a804b30ec5db83c5188500360338221025a0974005840d080a0054081859b1922176c2ea841305f200741db828904e6065c2cf84d90006391c089802509d200341028be517da0f145d8400d8062022c289800d087e393c1be834f007e28d446b81b113d5) (q (ReplayFast.packedGroup 6 0x19c008400f84fa0abc009800b001a0004209805b000e171c20684050bba08d4007401187b205ca007c0990442033c068800f1566005c04b820b00620d1c014823b060e052400c8bf0801b002c00980cf01a2000401e8011003610340068015820e012456a8b1304062bc2006c0010036103400880130826002c068805b000e00f4202800d02b200d428d8499014a128c00a85bd04e9003600580cf01a2003c01e801f0b42166c55980a31dba0054039807500ee0504006401f80162acc06780d1001e00f400b851b051a3684018802d031a01cc03a800d0191006e13d800105920044009800b01a200f455984050029006600f8732802f12f425081a7068d0056051801b040d0046009800b00b6001c01e81550122010c008827b02ea0102008c00b002602440218007076e002c000801301a2033c20682c902aa003c0038ab3080a177400880d900620d1c084819d061214d433c80208023364c00840138066002c01e8013060a0272008c27b156605ac0b28004800f0004005803d00aa019406880070cca33dc026802b0321001e000800b007a015403280cf01a2076c0038097002a03e40084015801600f402a8065059200461178190800f0004005803d00aa019420980cf01a2003c723840d080a001c0088e451a3e386400b84af034e046401281448023001c005803d00aa019406780d1001e391c0ed85bd021a03e4016818d020e01cc03a80f706fe0a7c006815903ca146c6c6400d838a02342378535080610dc0668018800f002c01e805500ca177c1648191009a01d41714001800e002c000805b001a005c72280110029005e06780d1063a037c0174015850a0eda003c0110002001c17c8014800f002c00080d1019e003418d804900b6037c008800f007a001c05f82fd05f60cb453981070c52189c3158285051209c41dd8cd3014201c4668811f031a01cc257876907be0f5416d8017004e0066638810b03a1005e40b80ac800f003407784a90016000406880cf0636004402d800f007a0434023800100160344067800d0636012402d818d0022001c06f800f1cea368c07582d2800f002c06880cf0636012406f803d01c236340168633000e01cc0b7401184fa0036000805b001600f400680bf05fa005c17c801100320a1c0118e45076d008e139828705f202fc1738e4d14e6189c314832d05f60bf400780a1010a047c011807300ee128c25785a900f60b6c1ee8817004e042a00cc00b0002003418b80bf05fa005c17c82fb14e618a41738e4d00220cb4068805b007a012c00c81d9009e008c022404f9d26002a00cc00f0031012e05080f703d60a3414f83b6802f003417c8016808b0c5c00580d100b6003c01e8095005a081c00d83f707fa0d1c4dc890d142228340c281308063038c07340178002003405f82c5062e002c068800f007a09ec13f82e705f6393400b8018803f01fc07240198146081c00d807b120a0fdc1a383fd0309005e006800105fa00460078534801b00040068011002b002c110800f047608d4018401185ae0c6c000800b001a088406780d100b6003c13d827f0476005c008809701b2389c022804b032d00460ed8014801b003400c80010016003c0088781188e310400f8c490ac226fc4f080c51229007e0078d2d076e064468f824709d606543b44011801a000402d801100160344007801f008f0064005803d040e048402280eb015d007e00c800b01a200f4696800f040e14d40b682a307650036000805b001900560c484a1003e12dc77682251cb1003613382d7001600f406880cf002a1c1c13d831b0022003c051820700ea0a74006807b120a011403f83aa808b28b44f089150252286200ac1db05320162008c00b007a033c008801901220554068817505e20054020c3b703b20564137802d0ede01ac06a8bb7020a30ea00ac1db028e0434256821d0321004616b831b021a05d413f876f09410006000800b007a019417d8e5e80030044005803d00ca0054000801986361e0457840158022002c01e806505ae0c6c000ce5f007a058c0b48000802300640058033044200443c08c41176e311c61d84c900720974696822b189230641a08561071d0046005803d00ca005400c803300a20154029876502f6173c1c18011008a1062018c25d0116065c018856101850046008840b003a03ac62040198082002c01e8065002a00cc00c80458382397a00cc01104420b5c0c9800b007a019402a8419039a09e4383801904da1dbc0a580168083002c00a840b1d610056005803d00ca014402a8053002a01040228781001600f4032805100aa014c6208c0115e22edc6238c3d1876001401c84c906821be43388ce71daa0fa41f38369187e10641458e6f188a124c2b78c490796190c2b08176808b0c6c155817b000a18a420c849302ce397a020c00b007a0194028805305ae0c6c002801500aa000c0198041083201141348d2d03d208ac31486370412124c1c1828a808b002c01e806500a2005416b831b00a601543318005006601040d384191cbe0044110800b007a0194028831b00aa004c0018019092618a4041819704da067a020c0550e0e389c6d3814d1cbd00ce054800a802b0ff402083bb001600f4032805100aa014c02380330f0231046008af1176e311c61e8c3b000a1d2426486f90dfa19c43ac871307d2) (ReplayFast.packedGroup 4 0x101c01340098c02002200fc613003d00263038008806b38640fb40339b4a0002018c23f014e131a017c8db14a5009601281b8801300940044005804a0012015c00105ba0a1c008801504de0004092806b189630ec5db812718550096015802515e100ae589820315a900a6257842103f9009e1da8c6e801b0004031800c804b09ec5594023854a02046d64021868e0ed4146401f8a6a0036183800d082e000200ccc7317d60814620400d860a00040928019002208dc110840f082a101c09a800c80370d1c00b400d9cee11bc677828d076a00ec1ec800c80330c140008237002214ac00d82730a4614a400182490032103c15980788033166c00c401b800204d400080110a4614ac11b8221051a07c403084150006103c203846f076a006c01d80ff18aa05245f7400d801a315200dc439023a10d403e8a4906c500660dd856e802f0d3c0d4838b00d9005609a80008027002c1c1400d801a05244848bec802304f4000400f80c60002006cbb102922ee2005c0bd0181001e463808913d500060098001000e002c0688e2e800f002c00980cf01a2000401e800d0132003c20680150026002c0068093007a016c000800f010e103404c8413019e034400383b703b2025c183846f0022005c06c8af515220f2c5864017804a1694101803e8023))) (q (ReplayFast.packedGroup 3 0x174030800f000a007c3b740058006005c70c8035051a09842e78004804b33bc1a3803700372edc61d89091885002e00683b10012004400080f1168a18243b48001026a2d14314840f080e005403c800100c60cb407880330386368c1da8e1900350026015800d02b2015426c8001027a00a40058135082e103c01386070c0200241d982a1004900a60ed84af03fa12d42c28248804f00a42d4400b80623bba002c00b005a330403e8004803307e41c140158022310400a8bbf18a231cc0138c33003231dc2e6808e80330a1c00c40278032009c13b8c76804f314400a8bbf18e6132401c8c410b9a000409280bb081e) (q (ReplayFast.packedGroup 2 0x3c00e4003801e000a002c0050add00260fb80570031001e08d8022800b0014005800d00120ec400780110002005409a8417082a01842078407016a0084092828d19de0ed401280070036000c15f8017005d001e0018007002f09840094005802200341d880090002005409a813b0266105420783b70002) (ReplayFast.packedGroup 1 0x4008801500c204cc20a80051c32001400180090055000e00385cf04c2000a002c0050015000e00180128017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21087 : (runProg 6 (evenMask 217) (s21087,get4 s21087 0) p21087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h68 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4156 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z974 20),(R (R Z5792 u38 38) u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z2274 108),(R (R Z7308 u24 24) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3208⟩,⟨⟨Z244,(R (R Z4606 u38 38) u102 102),Z244,Z244⟩,⟨(R u90 Z1328 90),Z6056,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7562 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3375⟩,⟨⟨(R u90 Z497 90),Z4989,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1541 94),(R (R Z6372 u24 24) u88 88),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨(R u15 Z732 15),Z5372,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2027 u104 104),Z6669,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2943 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5808 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2303,(R (R (R Z7408 u24 24) u88 88) u116 116),Z2303,Z2303⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z297 u102 102),Z4660,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1382,Z6140,Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R Z7802 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩,⟨⟨(R u79 Z557 79),Z5039,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6416 u99 99),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2781,Z3699⟩,⟨⟨(R u79 Z753 79),Z5412,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2108,(R (R Z6955 u24 24) u88 88),Z2108,Z2108⟩,(R u90 Z3006 90),Z3971⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4434 u38 38) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1153 u24 24),Z5828,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2349,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2349,Z2349⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4790 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,Z6203,Z1413,Z1413⟩,(R u113 Z2540 113),Z3524⟩,⟨⟨(R u15 Z621 15),(R (R Z5139 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6548 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z2820 63),Z3761⟩,⟨⟨(R u79 Z788 79),Z5636,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2143,(R (R Z7089 u24 24) u88 88),Z2143,Z2143⟩,(R u127 Z3062 127),Z4032⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R (R Z4517 u38 38) u102 102),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u90 Z1264 90),Z5863,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2390,(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),Z2390,Z2390⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z441 65),Z4905,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1481 94),(R (R Z6296 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2594,Z3589⟩,⟨⟨(R Z695 u30 30),(R (R Z5318 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1919 u102 102),(R Z6600 u99 99),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2871,Z3827⟩,⟨⟨Z864,(R (R Z5722 u38 38) u102 102),Z864,Z864⟩,⟨(R u108 Z2178 108),(R (R Z7202 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3119 u116 116),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4168,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R (R Z5796 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2278 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u94 Z3218 94)⟩,⟨⟨Z261,(R (R Z4614 u38 38) u102 102),Z261,Z261⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6080,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2477 u44 44),(R (R Z7566 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3393⟩,⟨⟨Z512,Z5010,Z512,Z512⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z6380 u24 24) u88 88),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u113 Z2738 113),Z3645⟩,⟨⟨(R u15 Z739 15),(R (R Z5385 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2040,Z6700,Z2040,Z2040⟩,Z2961,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5812 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2321,(R Z7465 u116 116),Z2321,Z2321⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z308 15),Z4684,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z6163,Z1390,Z1390⟩,⟨(R u113 Z2528 113),(R Z7822 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨(R Z588 u44 44),Z5052,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1644 94),Z6444,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2792,Z3718⟩,⟨⟨(R u15 Z759 15),(R (R Z5455 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2119,(R (R Z7006 u99 99) u116 116),Z2119,Z2119⟩,Z3012,Z3986⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4450,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1171,Z5835,Z1171,Z1171⟩,⟨Z2355,(R (R Z7510 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4868 u38 38) u102 102),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u90 Z1424 90),Z6212,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2544 49),Z3540⟩,⟨⟨(R u79 Z646 79),(R (R Z5159 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),(R Z6564 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2834 127),Z3765⟩,⟨⟨(R u79 Z793 79),Z5647,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2153,(R (R Z7094 u24 24) u88 88),Z2153,Z2153⟩,Z3073,Z4046⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1316 90),Z5882,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2397,(R (R (R Z7543 u24 24) u88 88) u116 116),Z2397,Z2397⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z450 65),Z4917,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1528 94),Z6336,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u113 Z2633 113),Z3613⟩,⟨⟨Z708,(R (R Z5343 u38 38) u102 102),Z708,Z708⟩,⟨Z1977,Z6615,Z1977,Z1977⟩,(R Z2884 u24 24),Z3832⟩,⟨⟨(R u90 Z908 90),Z5728,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2203,(R (R Z7207 u24 24) u88 88),Z2203,Z2203⟩,(R u63 Z3138 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1052,(R (R Z5800 u38 38) u102 102),Z1052,Z1052⟩,⟨(R u108 Z2284 108),(R (R Z7318 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u94 Z3222 94)⟩,⟨⟨Z275,Z4628,Z275,Z275⟩,⟨Z1361,(R (R Z6114 u24 24) u88 88),Z1361,Z1361⟩,⟨(R u108 Z2499 108),(R (R Z7753 u98 98) u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3412⟩,⟨⟨(R u15 Z519 15),(R (R Z5024 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6389 u24 24) u88 88) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2750,Z3665⟩,⟨⟨(R u79 Z744 79),(R (R Z5389 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6905,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2977,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4310,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1111 94),(R (R Z5816 u38 38) u102 102),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2331,(R (R Z7493 u24 24) u88 88),Z2331,Z2331⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1399 20),(R (R Z6177 u24 24) u88 88),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2532 113),Z3465⟩,⟨⟨(R u68 Z599 68),Z5075,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2801,Z3733⟩,⟨⟨(R u15 Z763 15),Z5595,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2130,(R (R Z7039 u24 24) u88 88),Z2130,Z2130⟩,(R u63 Z3025 63),Z4002⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4470,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1179 u88 88),Z5847,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2364,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z2364,Z2364⟩,(R u63 Z3271 63)⟩,⟨⟨(R u68 Z390 68),(R (R Z4874 u38 38) u102 102),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1433 90),Z6232,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u49 Z2548 49),Z3559⟩,⟨⟨(R u79 Z659 79),(R (R Z5163 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R (R Z6576 u99 99) u104 104),Z1871,Z1871⟩,(R u127 Z2846 127),Z3774⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5676 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2163 108),(R Z7139 u99 99),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3094 u44 44),Z4064⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4590 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5926 u104 104),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2401,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2401,Z2401⟩,Z3318⟩,⟨⟨Z460,(R (R Z4943 u38 38) u102 102),Z460,Z460⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z6354 u24 24) u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u20 Z2656 20),Z3617⟩,⟨⟨Z715,Z5356,Z715,Z715⟩,⟨Z1984,Z6628,Z1984,Z1984⟩,(R (R Z2909 u88 88) u104 104),Z3854⟩,⟨⟨(R u20 Z924 20),Z5738,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2212 u44 44),(R (R (R Z7212 u24 24) u88 88) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3166 127),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,(R (R Z5804 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u108 Z2291 108),(R (R Z7399 u24 24) u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u63 Z3234 63)⟩,⟨⟨Z287,Z4637,Z287,Z287⟩,⟨Z1375,(R Z6132 u98 98),Z1375,Z1375⟩,⟨(R u49 Z2514 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432⟩,⟨⟨(R u79 Z543 79),(R (R Z5028 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2776 u38 38),Z3690⟩,⟨⟨(R u79 Z748 79),Z5399,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2095,(R (R Z6946 u24 24) u88 88),Z2095,Z2095⟩,(R Z2991 u26 26),Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,Z5821,Z1121,Z1121⟩,⟨Z2344,(R (R Z7499 u24 24) u88 88),Z2344,Z2344⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z335 79),Z4712,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1403 20),Z6184,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2536 113),Z3493⟩,⟨⟨(R u68 Z608 68),Z5082,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6535 u98 98) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2805 u102 102),Z3756⟩,⟨⟨(R u15 Z767 15),(R (R Z5618 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2135,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2135,Z2135⟩,(R u127 Z3049 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),Z5853,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2378,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2378,Z2378⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z415 1),Z4886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z6260 u99 99),Z1447,Z1447⟩,(R u113 Z2572 113),Z3575⟩,⟨⟨Z684,Z5173,Z684,Z684⟩,⟨(R Z1894 u38 38),(R Z6588 u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z2852 127),Z3813⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5718 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2169,Z7162,Z2169,Z2169⟩,(R u108 Z3107 108),(R (R Z4086 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4598 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),Z6036,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨(R Z482 u26 26),Z4980,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u49 Z2706 49),Z3632⟩,⟨⟨(R u15 Z726 15),Z5366,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2001,Z6660,Z2001,Z2001⟩,(R u49 Z2920 49),Z3861⟩,⟨⟨(R Z965 u84 84),Z5749,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2241 u99 99),(R Z7255 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3194,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4158,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z979 20),(R (R Z5793 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z2275 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u94 Z3212 94)⟩,⟨⟨Z247,(R (R Z4608 u38 38) u102 102),Z247,Z247⟩,⟨(R u90 Z1329 90),(R Z6064 u98 98),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2454,(R (R Z7563 u24 24) u88 88),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R u90 Z501 90),(R (R Z5003 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1542 94),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R u15 Z734 15),(R (R Z5382 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2028 u99 99) u104 104),Z6672,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u113 Z2946 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4270,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R (R Z5809 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2304,(R (R Z7409 u24 24) u88 88),Z2304,Z2304⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z298 u102 102),Z4664,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1383,(R Z6144 u104 104),Z1383,Z1383⟩,⟨(R u113 Z2525 113),Z7804,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨Z562,Z5042,Z562,Z562⟩,⟨(R (R Z1628 u24 24) u30 30),Z6420,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,Z2783,Z3703⟩,⟨⟨(R u79 Z754 79),Z5413,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2110,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2110,Z2110⟩,(R u90 Z3007 90),Z3976⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4436 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z5832,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2351,(R (R Z7506 u24 24) u88 88),Z2351,Z2351⟩,Z3264⟩,⟨⟨(R u79 Z346 79),Z4796,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1414 20),Z6204,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2541,Z3536⟩,⟨⟨(R u15 Z622 15),Z5144,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u36 36),(R Z6555 u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2821 63),Z3762⟩,⟨⟨(R u79 Z790 79),Z5638,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2144,(R (R Z7091 u24 24) u88 88),Z2144,Z2144⟩,(R u127 Z3063 127),Z4034⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R (R Z4518 u38 38) u102 102),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨(R u90 Z1265 90),Z5864,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2393,(R (R (R Z7537 u24 24) u88 88) u99 99),Z2393,Z2393⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z446 65),Z4910,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1482 94),Z6304,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2597 49),Z3591⟩,⟨⟨Z702,Z5320,Z702,Z702⟩,⟨(R Z1920 u102 102),(R Z6604 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2873,Z3829⟩,⟨⟨(R u20 Z876 20),(R (R Z5723 u38 38) u102 102),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z2181,(R (R Z7203 u24 24) u88 88),Z2181,Z2181⟩,Z3124,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4170,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,(R (R Z5797 u38 38) u102 102),Z1027,Z1027⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7314 u24 24) u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u94 Z3219 94)⟩,⟨⟨(R Z269 u38 38),(R (R Z4616 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1334 90),Z6095,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2478,(R (R Z7740 u98 98) u99 99),Z2478,Z2478⟩,Z3395⟩,⟨⟨(R u15 Z513 15),(R (R Z5021 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1546 94),(R (R Z6385 u24 24) u88 88),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u113 Z2739 113),Z3647⟩,⟨⟨(R u15 Z741 15),(R (R Z5386 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,Z6712,Z2050,Z2050⟩,Z2965,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5813 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2326,(R (R Z7489 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z309 15),Z4694,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,Z6164,Z1392,Z1392⟩,⟨(R u113 Z2529 113),Z7839,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5053,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1645 94),Z6448,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2794,Z3719⟩,⟨⟨(R u15 Z760 15),(R (R Z5473 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2121,(R Z7013 u116 116),Z2121,Z2121⟩,Z3018,Z3992⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4456,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1174,Z5838,Z1174,Z1174⟩,⟨Z2358,(R (R Z7511 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z4869 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1426,Z6219,Z1426,Z1426⟩,(R u49 Z2545 49),Z3542⟩,⟨⟨(R u79 Z647 79),(R (R Z5160 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1787 u36 36),(R Z6568 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2837 127),Z3769⟩,⟨⟨(R u79 Z794 79),Z5651,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2154,(R Z7131 u98 98),Z2154,Z2154⟩,Z3082,Z4052⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4534,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1317 90),Z5886,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2398 u102 102),(R (R Z7544 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z452 65),Z4920,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1529 94),Z6344,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 Z2635 113),Z3614⟩,⟨⟨(R u94 Z711 94),Z5345,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1978,Z6616,Z1978,Z1978⟩,(R (R Z2906 u104 104) u116 116),Z3842⟩,⟨⟨(R Z913 u84 84),Z5734,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2204,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2204,Z2204⟩,(R u63 Z3140 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R (R Z5801 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7319 u24 24) u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u94 Z3223 94)⟩,⟨⟨Z276,Z4632,Z276,Z276⟩,⟨Z1366,(R (R Z6115 u24 24) u88 88),Z1366,Z1366⟩,⟨(R Z2504 u104 104),(R Z7755 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3417⟩,⟨⟨(R u15 Z525 15),(R (R Z5025 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2753,Z3668⟩,⟨⟨(R u79 Z745 79),Z5390,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6918 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z2986,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5817,Z1112,Z1112⟩,⟨Z2338,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2338,Z2338⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z328 79),Z4706,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,(R (R Z6178 u24 24) u88 88),Z1400,Z1400⟩,(R u113 Z2533 113),Z3467⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5077,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6472,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2802 u102 102),Z3735⟩,⟨⟨(R u15 Z764 15),(R (R Z5599 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2131,(R (R Z7054 u24 24) u88 88),Z2131,Z2131⟩,(R u63 Z3036 63),Z4006⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4478 u38 38) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1180 u88 88),Z5848,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2367,(R (R (R Z7525 u24 24) u88 88) u98 98),Z2367,Z2367⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4876,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1436 90),(R (R Z6237 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u49 Z2549 49),Z3560⟩,⟨⟨(R u79 Z660 79),(R (R Z5164 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,(R Z6579 u99 99),Z1885,Z1885⟩,(R u127 Z2847 127),Z3794⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5698,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2165 108),Z7146,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3096 u44 44),Z4072⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4592 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5930,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨Z470,Z4945,Z470,Z470⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z6356 u24 24) u88 88),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u20 Z2665 20),Z3618⟩,⟨⟨(R u94 Z716 94),Z5359,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1989,(R Z6632 u104 104),Z1989,Z1989⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3858⟩,⟨⟨Z960,Z5743,Z960,Z960⟩,⟨(R Z2214 u44 44),(R (R Z7213 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,(R (R Z5805 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2295,(R (R (R Z7401 u24 24) u88 88) u98 98),Z2295,Z2295⟩,(R u63 Z3235 63)⟩,⟨⟨Z294,Z4638,Z294,Z294⟩,⟨Z1376,(R Z6135 u99 99),Z1376,Z1376⟩,⟨(R u49 Z2515 49),(R (R Z7781 u99 99) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3433⟩,⟨⟨(R u79 Z544 79),Z5030,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6399 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2777 u38 38),Z3691⟩,⟨⟨(R u79 Z749 79),Z5400,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2096,(R (R Z6947 u24 24) u88 88),Z2096,Z2096⟩,(R u90 Z2995 90),Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4360,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1122 94),Z5823,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2345,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2345,Z2345⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z340 79),Z4718,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z6196 u98 98),Z1404,Z1404⟩,(R u113 Z2537 113),Z3495⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5084,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6536 u98 98) u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2806,Z3758⟩,⟨⟨(R u15 Z768 15),(R (R Z5619 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2136,(R (R (R Z7086 u24 24) u88 88) u99 99),Z2136,Z2136⟩,(R u127 Z3050 127),Z4024⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z4498,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R Z1259 u26 26),Z5854,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2380,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2380,Z2380⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z426 1),Z4887,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1470 u30 30),Z6272,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2574 113),Z3577⟩,⟨⟨Z689,Z5175,Z689,Z689⟩,⟨(R Z1896 u38 38),(R (R Z6591 u99 99) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2855,Z3814⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5719 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2172,Z7169,Z2172,Z2172⟩,(R u108 Z3109 108),(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4600 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z6046 u24 24) u88 88),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7555 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3326⟩,⟨⟨(R Z483 u26 26),(R (R Z4982 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R Z6367 u24 24) u88 88) u99 99),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u49 Z2707 49),Z3633⟩,⟨⟨(R u15 Z727 15),Z5369,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2019,(R Z6663 u116 116),Z2019,Z2019⟩,(R u49 Z2921 49),Z3863⟩,⟨⟨(R Z966 u84 84),Z5750,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2269 108),(R Z7290 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3198,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4160,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z985 20),(R (R Z5794 u38 38) u102 102),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z7311 u24 24) u88 88) u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u94 Z3213 94)⟩,⟨⟨Z249,(R (R Z4610 u38 38) u102 102),Z249,Z249⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6067 u99 99),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2469,(R (R (R Z7564 u24 24) u88 88) u116 116),Z2469,Z2469⟩,Z3380⟩,⟨⟨(R u90 Z504 90),Z5008,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,(R u113 Z2732 113),Z3642⟩,⟨⟨(R u15 Z735 15),(R (R Z5383 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2038,(R Z6691 u116 116),Z2038,Z2038⟩,(R u113 Z2947 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4278 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z5810 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2318,(R (R Z7410 u24 24) u88 88),Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z299 u102 102),Z4676,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨(R u113 Z2526 113),Z7807,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3455⟩,⟨⟨Z565,Z5047,Z565,Z565⟩,⟨(R Z1629 u30 30),(R Z6424 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2788,Z3706⟩,⟨⟨(R u79 Z755 79),Z5414,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2113,(R (R Z6957 u24 24) u88 88),Z2113,Z2113⟩,(R u90 Z3009 90),Z3978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4440,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5833,Z1167,Z1167⟩,⟨Z2352,(R (R Z7508 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3265 63)⟩,⟨⟨Z349,(R (R Z4850 u38 38) u102 102),Z349,Z349⟩,⟨(R u90 Z1421 90),(R Z6208 u104 104),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2542 49),Z3538⟩,⟨⟨(R u15 Z634 15),(R (R Z5157 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R Z6556 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z2824 63),Z3763⟩,⟨⟨(R u79 Z791 79),Z5639,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2145,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2145,Z2145⟩,Z3068,Z4036⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z4519 u38 38) u102 102),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1287,Z5865,Z1287,Z1287⟩,⟨(R Z2395 u102 102),(R (R (R Z7538 u24 24) u88 88) u99 99),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4912 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z6312 u98 98),Z1499,Z1499⟩,(R u49 Z2598 49),Z3594⟩,⟨⟨(R u94 Z705 94),Z5323,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1922 u102 102),Z6607,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2881 u24 24),Z3830⟩,⟨⟨(R u20 Z877 20),(R (R Z5724 u38 38) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2187 u98 98),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u63 Z3127 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4172,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R (R Z5798 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z7316 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3220⟩,⟨⟨(R Z270 u38 38),(R (R Z4618 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1338 90),Z6100,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2479 u44 44),(R Z7744 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3397⟩,⟨⟨(R u15 Z517 15),(R (R Z5022 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1550 94),(R (R Z6386 u24 24) u88 88),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨(R u79 Z742 79),(R (R Z5387 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6887 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2966,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R (R Z5814 u38 38) u102 102),Z1109,Z1109⟩,⟨Z2328,(R (R (R Z7491 u24 24) u88 88) u98 98),Z2328,Z2328⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z315 15),Z4696,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,Z6168,Z1393,Z1393⟩,(R u113 Z2530 113),Z3462⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5054,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1657 u88 88),(R Z6456 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2797,Z3722⟩,⟨⟨(R u15 Z761 15),(R (R Z5477 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2125,(R (R Z7019 u104 104) u116 116),Z2125,Z2125⟩,(R u63 Z3019 63),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4460,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1176 u88 88),Z5840,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z2360,Z2360⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4872 u38 38) u102 102),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1427,Z6220,Z1427,Z1427⟩,(R u49 Z2546 49),Z3543⟩,⟨⟨(R u79 Z648 79),(R (R Z5161 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),(R Z6571 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2840 127),Z3771⟩,⟨⟨Z810,(R (R Z5654 u38 38) u102 102),Z810,Z810⟩,⟨Z2155,(R Z7133 u98 98),Z2155,Z2155⟩,Z3086,Z4058⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4548,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1318 90),(R (R Z5898 u24 24) u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2399 u102 102),(R (R Z7545 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3316⟩,⟨⟨Z455,Z4939,Z455,Z455⟩,⟨(R u94 Z1530 94),Z6348,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2645 u99 99) u116 116),Z3615⟩,⟨⟨Z712,Z5346,Z712,Z712⟩,⟨Z1980,Z6623,Z1980,Z1980⟩,(R (R Z2907 u88 88) u116 116),Z3847⟩,⟨⟨Z917,Z5735,Z917,Z917⟩,⟨(R Z2210 u44 44),(R (R Z7209 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3153 127),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z5802 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7363 u99 99) u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3224⟩,⟨⟨Z284,Z4634,Z284,Z284⟩,⟨Z1369,(R (R Z6116 u24 24) u88 88),Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z7758 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨(R u15 Z531 15),(R (R Z5026 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2768,Z3686⟩,⟨⟨(R u79 Z746 79),Z5393,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R Z6929 u116 116),Z2083,Z2083⟩,(R Z2989 u26 26),Z3894⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4334 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1119 94),Z5819,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2342,(R (R Z7497 u24 24) u88 88),Z2342,Z2342⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z331 79),Z4708,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R (R Z6179 u24 24) u88 88),Z1401,Z1401⟩,(R u113 Z2534 113),Z3488⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R (R Z5079 u38 38) u102 102),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6487,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2803 u102 102),Z3739⟩,⟨⟨(R u15 Z765 15),Z5601,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2133,(R (R Z7068 u24 24) u88 88),Z2133,Z2133⟩,(R u63 Z3037 63),(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4480 u38 38) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,Z5850,Z1181,Z1181⟩,⟨Z2375,(R (R (R Z7527 u24 24) u88 88) u98 98),Z2375,Z2375⟩,(R u63 Z3273 63)⟩,⟨⟨Z406,Z4881,Z406,Z406⟩,⟨Z1439,(R (R Z6238 u24 24) u88 88),Z1439,Z1439⟩,(R u49 Z2550 49),Z3561⟩,⟨⟨Z671,Z5166,Z671,Z671⟩,⟨(R Z1892 u38 38),(R Z6580 u99 99),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z2849 127),Z3799⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5702,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2166 108),(R Z7152 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3100 108),Z4074⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4594 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1322 90),Z6032,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨Z472,Z4948,Z472,Z472⟩,⟨(R u94 Z1535 94),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R Z2668 u36 36),Z3619⟩,⟨⟨(R u94 Z717 94),(R (R Z5364 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1990,(R Z6649 u104 104),Z1990,Z1990⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3859⟩,⟨⟨Z961,Z5747,Z961,Z961⟩,⟨(R u108 Z2218 108),(R (R Z7214 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3185,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4262,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z5806 u38 38) u102 102),Z1074,Z1074⟩,⟨Z2300,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2300,Z2300⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z295 u102 102),Z4648,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1377,(R Z6136 u99 99),Z1377,Z1377⟩,⟨(R u49 Z2518 49),(R Z7786 u99 99),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u79 Z550 79),Z5032,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2778 u38 38),Z3696⟩,⟨⟨(R u79 Z750 79),Z5402,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2104,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2104,Z2104⟩,(R u90 Z2998 90),Z3931⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4422,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1125 u88 88),Z5824,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2347,(R (R (R Z7503 u24 24) u88 88) u99 99),Z2347,Z2347⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z341 79),Z4720,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1411 20),(R Z6199 u99 99),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u113 Z2538 113),Z3496⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5124,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6540 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u63 Z2814 63),Z3759⟩,⟨⟨(R u79 Z785 79),(R (R Z5621 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2141,(R (R Z7087 u24 24) u88 88),Z2141,Z2141⟩,(R u127 Z3051 127),Z4028⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z4510,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R Z1260 u26 26),Z5855,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2384,(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),Z2384,Z2384⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z434 65),Z4899,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),Z6292,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2576 113),Z3578⟩,⟨⟨(R Z692 u30 30),Z5178,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1912,(R Z6595 u99 99),Z1912,Z1912⟩,Z2859,Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5720 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2174 108),(R (R Z7174 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3113 108),Z4092⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4602 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z6047 u24 24) u88 88),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7556 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R Z484 u26 26),Z4984,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u49 Z2712 49),Z3635⟩,⟨⟨(R u15 Z730 15),Z5370,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6667,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u49 Z2929 49),Z3864⟩,⟨⟨(R Z967 u84 84),(R (R Z5789 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z7293 u24 24) u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3200 u30 30),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4164,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5795 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7312 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3214⟩,⟨⟨Z258,(R (R Z4612 u38 38) u102 102),Z258,Z258⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6071,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R Z2475 u44 44),(R (R (R Z7565 u24 24) u88 88) u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3392⟩,⟨⟨Z507,Z5009,Z507,Z507⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z6379 u24 24) u88 88),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,(R u113 Z2733 113),Z3644⟩,⟨⟨(R u15 Z737 15),(R (R Z5384 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2039,Z6695,Z2039,Z2039⟩,(R u113 Z2958 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4280 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R (R Z5811 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2319,(R (R Z7458 u99 99) u116 116),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨Z1389,Z6156,Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z7814,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5050,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6428,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z2790,Z3716⟩,⟨⟨(R u79 Z757 79),Z5417,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2116,(R (R Z6958 u24 24) u88 88),Z2116,Z2116⟩,(R u90 Z3010 90),Z3980⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨Z1168,Z5834,Z1168,Z1168⟩,⟨Z2354,(R (R (R Z7509 u24 24) u88 88) u116 116),Z2354,Z2354⟩,(R u63 Z3266 63)⟩,⟨⟨Z353,Z4852,Z353,Z353⟩,⟨(R u90 Z1423 90),Z6211,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2543 49),Z3539⟩,⟨⟨(R u79 Z645 79),(R (R Z5158 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R (R Z6559 u98 98) u116 116),Z1783,Z1783⟩,(R u63 Z2826 63),Z3764⟩,⟨⟨(R u79 Z792 79),Z5643,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2146,(R (R Z7093 u24 24) u88 88),Z2146,Z2146⟩,Z3071,Z4038⟩⟩,⟨⟨⟨Z194,(R (R Z4520 u38 38) u102 102),Z194,Z194⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5869,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R Z2396 u102 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z449 65),Z4916,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6328,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u49 Z2610 49),Z3595⟩,⟨⟨Z706,Z5341,Z706,Z706⟩,⟨Z1923,Z6608,Z1923,Z1923⟩,(R Z2883 u24 24),Z3831⟩,⟨⟨(R Z889 u26 26),Z5725,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2189,(R (R (R Z7206 u24 24) u88 88) u99 99),Z2189,Z2189⟩,(R u63 Z3128 63),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,(R (R Z5799 u38 38) u102 102),Z1048,Z1048⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u94 Z3221 94)⟩,⟨⟨(R Z272 u38 38),(R (R Z4620 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1341,Z6104,Z1341,Z1341⟩,⟨(R u108 Z2492 108),(R Z7747 u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3399⟩,⟨⟨(R u15 Z518 15),(R (R Z5023 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6388 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2745 113),Z3663⟩,⟨⟨(R u79 Z743 79),(R (R Z5388 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6903 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2976,Z3882⟩⟩,⟨⟨⟨Z35,Z4306,Z35,Z35⟩,⟨(R u94 Z1110 94),(R (R Z5815 u38 38) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2330,(R (R (R Z7492 u24 24) u88 88) u99 99),Z2330,Z2330⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z318 15),Z4700,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,Z6176,Z1394,Z1394⟩,(R u113 Z2531 113),Z3463⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5073,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1659,(R Z6460 u99 99),Z1659,Z1659⟩,(R Z2800 u102 102),Z3724⟩,⟨⟨(R u15 Z762 15),Z5503,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2128,Z7023,Z2128,Z2128⟩,(R u63 Z3024 63),Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4466,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),Z5843,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,(R (R (R Z7523 u24 24) u88 88) u98 98),Z2361,Z2361⟩,(R u63 Z3270 63)⟩,⟨⟨(R u68 Z380 68),(R (R Z4873 u38 38) u102 102),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u90 Z1432 90),Z6228,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u49 Z2547 49),Z3553⟩,⟨⟨(R u79 Z657 79),(R (R Z5162 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R Z6572 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2841 127),Z3773⟩,⟨⟨Z811,(R (R Z5673 u38 38) u102 102),Z811,Z811⟩,⟨Z2156,(R Z7136 u98 98),Z2156,Z2156⟩,Z3093,Z4060⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4550,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5922,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2400 u102 102),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3317⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z6352 u24 24) u88 88),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,Z2652,Z3616⟩,⟨⟨(R u94 Z714 94),Z5348,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1983,Z6624,Z1983,Z1983⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3848⟩,⟨⟨(R u20 Z922 20),Z5736,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2211 u44 44),(R (R Z7211 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3154 127),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z5803 u38 38) u102 102),Z1070,Z1070⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7398 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3232 63)⟩,⟨⟨Z285,Z4636,Z285,Z285⟩,⟨Z1370,Z6120,Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R Z7765 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3420⟩,⟨⟨(R u79 Z539 79),(R (R Z5027 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2774 u38 38),Z3689⟩,⟨⟨(R u79 Z747 79),Z5394,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R (R Z6932 u24 24) u88 88),Z2084,Z2084⟩,(R Z2990 u26 26),Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4336 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1120 94),Z5820,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2343,(R (R (R Z7498 u24 24) u88 88) u116 116),Z2343,Z2343⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),Z4710,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1402 20),(R (R Z6180 u24 24) u88 88),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2535 113),Z3491⟩,⟨⟨(R u108 Z607 108),Z5081,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2804 u102 102),Z3741⟩,⟨⟨(R u15 Z766 15),Z5606,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2134,(R (R Z7083 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3045 127),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4490,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1247,Z5851,Z1247,Z1247⟩,⟨Z2377,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z414 1),Z4885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1445 u84 84),(R Z6256 u98 98),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u49 Z2551 49),Z3572⟩,⟨⟨Z676,Z5168,Z676,Z676⟩,⟨(R Z1893 u38 38),(R Z6587 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z2850 127),Z3810⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5717 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2168,Z7159,Z2168,Z2168⟩,Z3101,Z4080⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4596 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),Z6035,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R Z480 u26 26),Z4949,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1536 94),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2700,Z3620⟩,⟨⟨Z719,Z5365,Z719,Z719⟩,⟨Z1993,(R Z6652 u104 104),Z1993,Z1993⟩,Z2912,Z3860⟩,⟨⟨(R Z964 u84 84),Z5748,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2219 108),(R (R Z7254 u98 98) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3191,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5807 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2302,(R (R Z7407 u24 24) u88 88),Z2302,Z2302⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z296 u102 102),Z4658,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1381,Z6139,Z1381,Z1381⟩,⟨(R u49 Z2520 49),(R Z7793 u99 99),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3437⟩,⟨⟨(R u79 Z555 79),Z5038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z6404,Z1606,Z1606⟩,(R Z2779 u38 38),Z3697⟩,⟨⟨(R u79 Z751 79),Z5404,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2107,Z2107⟩,(R u90 Z3004 90),Z3955⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4426,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5827,Z1129,Z1129⟩,⟨Z2348,(R (R Z7504 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z343 79),Z4747,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1412 20),(R Z6200 u99 99),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2539 113),Z3517⟩,⟨⟨Z618,(R (R Z5129 u38 38) u102 102),Z618,Z618⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6544 u98 98) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u63 Z2815 63),Z3760⟩,⟨⟨(R u79 Z786 79),(R (R Z5622 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2142,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2142,Z2142⟩,(R u127 Z3057 127),Z4030⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4512,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u90 Z1262 90),Z5856,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2386,(R (R (R Z7535 u24 24) u88 88) u99 99),Z2386,Z2386⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z437 65),Z4901,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1478 94),(R (R Z6294 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R Z2593 u98 98) u116 116),Z3579⟩,⟨⟨(R Z694 u30 30),Z5316,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1918 u102 102),(R Z6596 u99 99),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2860,Z3826⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5721 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2175 108),(R (R Z7188 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3116 108),Z4098⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4604 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z6048 u24 24) u88 88),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3372⟩,⟨⟨(R Z485 u26 26),Z4987,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 Z1540 94),(R (R Z6371 u24 24) u88 88),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u49 Z2719 49),Z3637⟩,⟨⟨(R u15 Z731 15),Z5371,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6668,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u49 Z2932 49),Z3866⟩,⟨⟨(R u20 Z972 20),(R (R Z5791 u38 38) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z7307 u24 24) u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R Z3201 u30 30),(R (R Z4154 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21087 ok21087)
