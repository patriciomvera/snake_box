import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s26275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 103914654638229) (lf 100065759117336) (lf 103914654638229) (lf 103914654638229)) (node (lf 140750106329248) (lf 1004411579561197604) (lf 140750106329248) (lf 140750106329248)) (node (lf 16040927463) (lf 7231925398996240449556) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432583) (lf 3244381) (lf 84122371432583) (lf 84122371432583)) (node (lf 125356406513826) (lf 15033172012) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132727140421) (lf 1004413780866187334) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194345) (lf 882795692287361060) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035389081661512728588) (lf 878297595049787416) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 131948912148524) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482261) (lf 7305649318299359805448) (lf 16443482261) (lf 16443482261)) (node (lf 13872528070710259515448) (lf 1098979471933440056) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 1004392885984198664) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 7231862344203410636812) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105567))) (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 221207) (lf 8043591147639215128600) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 1004418176765280294) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803301) (lf 8117414150532183326740) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 90067113590792198824411146) (lf 117659824472116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 999912930287337614) (lf 1044957722653294666) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 8560280132286187012132) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025331) (lf 981883680853688372) (lf 134702591025331) (lf 134702591025331)) (node (lf 2040023) (lf 7231925392399170682888) (lf 2040023) (lf 2040023)) (node (lf 16712016057) (lf 891820483728162884) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715631349909) (lf 981902377450422358) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393267) (lf 1004423672310235144) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 6789203536828359393292) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050849))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 1826959) (lf 98966515908636) (lf 1826959) (lf 1826959)) (node (lf 4765294601) (lf 1044957721042681906) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 1044916484390387732) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 131953878499386) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 1044957723861254236) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 882798990822244394) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836929063844724740) (lf 13826023502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 963883575726948428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 138003542139083) (lf 8560136001704948105224) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 1098987168514834502) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361547) (lf 98965710602256) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 122604942393356) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892515) (lf 7748524300655548481548) (lf 1892515) (lf 1892515)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3195219) (lf 4765048839) (lf 4765048839)) (node (lf 1843361) (lf 981870486714155036) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 1004423675799896124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 6936777502612443775012) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 10939924496) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 136354072559706) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 6272559592575707807752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 9002902918560800620594) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 13086851116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 9150593980134220103758) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 945830694042075144) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980353213) (lf 9003056064037875679324) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537319477261) (lf 7896134284241535614992) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021021) (lf 1004413777510744084) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 6789140490831622602772) (lf 16443580645) (lf 16443580645)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1004423674189283364) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 8560090972305744085012) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3375457) (lf 79174032212100) (lf 79174032212100)) (node (lf 10847144907794593103878) (lf 98967723868206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249052440094493458500) (lf 1004418178912763974) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 2105585) (lf 891802891542118436) (lf 2105585) (lf 2105585))) (node (node (lf 9731956873) (lf 927848735823216664) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286629) (lf 1135026961187029036) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 8117306057544056471560) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 8117450201319434911804) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759285257) (lf 1135014320561684532) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 1004403881100640264) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 8560027917512914272268) (lf 778327) (lf 778327)) (lf 2023663))) (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 778263) (lf 1134990677303197720) (lf 778263) (lf 778263)) (node (lf 56630687883271) (lf 1004406082405629994) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355080093924) (lf 882786896194338836) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13624369291) (lf 3482023) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 136351522422836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465229) (lf 122609640030288) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867123) (lf 882796791798988838) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 1597484) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 7896134304032744914996) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040033) (lf 8560090965708674318344) (lf 2040033) (lf 2040033)) (node (lf 8255135803) (lf 8117477227315245695044) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 1135024766928781398) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 1098953083654496264) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 7231970430594467725324) (lf 876647) (lf 876647)) (lf 17248952545))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 6509830173) (lf 113260167282716) (lf 6509830173) (lf 6509830173)) (node (lf 7047094341) (lf 1004410481391730744) (lf 7047094341) (lf 7047094341)) (node (lf 16980517093) (lf 9003001981259928535060) (lf 16980517093) (lf 16980517093))) (node (node (lf 85771571798154) (lf 3391869) (lf 85771571798154) (lf 85771571798154)) (node (lf 16040452267) (lf 14362001484) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 1099005867393450088) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 945849385739747370) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516071190675) (lf 14631329882) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1008923970718318668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 8560172030501967134728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 945866977925791818) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 123154966773776) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 1044912086343999500) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 8117477196528920117260) (lf 1990851) (lf 1990851)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 8043708243428550230044) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1004411581708681284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 8560090981101837107236) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 138553498501216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 7231790284410349322248) (lf 1728661) (lf 1728661)) (node (lf 16712130743) (lf 9003056040948131495986) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 123158389325868) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685277846) (lf 9150566962934502342742) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861196) (lf 8117513223126915891208) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 1056879)) (node (node (lf 51131384569869) (lf 8265105194513416765456) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 990873288056496148) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876165) (lf 738671708118220820) (lf 1876165) (lf 1876165)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 7305739396888977145876) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 127005338427527) (lf 123156980039726) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695823) (lf 1044957722384859206) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 909817290051633188) (lf 8255332435) (lf 8255332435))) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 9150593962542034059310) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 6936741458422261956616) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 8117477222917199183932) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598984) (lf 1135014320695902262) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116994424628740248) (lf 891787499385962504) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827031) (lf 6567806579146423091212) (lf 1827031) (lf 1827031)) (lf 8658067577))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 1319063) (lf 8265123213309972791320) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 1004423674591936554) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960491) (lf 891794095449096212) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 117659958689846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 127558314950736) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389300) (lf 9002812842170206535722) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 8265123228703135580212) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983000) (lf 7453313342881852227592) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980598971) (lf 1098986069003206724) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 1117015865977405536) (lf 12416393353) (lf 12416393353)) (node (lf 1126003273486450858) (lf 1004393985764278284) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892581) (lf 8560136003903971360780) (lf 1892581) (lf 1892581)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813401) (lf 131951865233436) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857751449668) (lf 1044957721445335096) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16913400042) (lf 6567806592340562624548) (lf 16913400042) (lf 16913400042))) (node (node (lf 1140973579) (lf 3359103) (lf 1140973579) (lf 1140973579)) (node (lf 1433745) (lf 16643981388) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 6936606350433440595976) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 828760193340211250) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 16107724912) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 1117015860944044108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 7748524298456525225992) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 1044950569250865232) (lf 16980599029) (lf 16980599029))) (node (node (lf 8043618171440365453450) (lf 810727101253910544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950124) (lf 1004393986301149204) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876069) (lf 1098955282677628940) (lf 1876069) (lf 1876069)) (lf 3457297))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 11677319212) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 945863680263340100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 9002839860469435924516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 819754091852234796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 7748299118475156291592) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 882806687403638840) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 122606552866852) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 9003056017858387312648) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 85837127663781805736280076) (lf 6641530511643681980440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1098959680724262932) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 8117315071340380995604) (lf 15369543845) (lf 15369543845)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 8117414157133615890572) (lf 1116976278525018136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940561512599404548) (lf 1004411579695415334) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032805) (lf 9002839851673342902292) (lf 8121032805) (lf 8121032805))) (node (node (lf 5033517067) (lf 3309923) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 122609103142986) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1044925280483409956) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878304192388087836) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 8043618184630142189620) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650839) (lf 7748398197666958622728) (lf 16577650839) (lf 16577650839)) (node (lf 16712114361) (lf 1098981670956695612) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094462601) (lf 138551552344140) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 122604673957896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 7453250294686092181516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658034785))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 1269903) (lf 9298167903037351002136) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 1004410480989077554) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925323) (lf 9002902902068126203924) (lf 1925323) (lf 1925323))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 138550679928886) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223437) (lf 1044950569250971730) (lf 6510223437) (lf 6510223437)) (node (lf 13724936103172250566708) (lf 846770193803214890) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944596496389) (lf 13087719478) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 8265069186607118663734) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626072694859) (lf 7231970428395444469768) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 909835981749305414) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 85771570872336) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 891789698409218060) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 882782498147827724) (lf 1876131) (lf 1876131)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3457359) (lf 4764803079) (lf 4764803079)) (node (lf 10805780625) (lf 981870486713892892) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1004411581171810364) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8117333094534983532580) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 16107552912) (lf 123159664394326) (lf 16107552912) (lf 16107552912)) (node (lf 12470512453668770955282) (lf 7748263089678137262088) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 882803388868755506) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 16913031292) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 8855401038958056620110) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 909801896888844296) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 1099005860212703312) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237069845) (lf 810727102864588816) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 1004406080929234964) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 9003001976861882023948) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 10773348923200854310916) (lf 622636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 1044942872669577284) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 8560136017098110894116) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 44531361898505) (lf 10939990040) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 1135006070465789996) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810581) (lf 6272631650169745866760) (lf 1810581) (lf 1810581)) (node (lf 66528440393833) (lf 8560181064089500958776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423445291032) (lf 127558314950719) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980386013) (lf 8117234002149041668108) (lf 16980386013) (lf 16980386013)) (lf 115457138689183988937637950)) (node (node (lf 103914386186389) (lf 9297861658262689251352) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 1004403882979688484) (lf 1548449) (lf 1548449)) (node (lf 7047274567) (lf 8117333085738890510356) (lf 7047274567) (lf 7047274567)) (lf 3473695))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 103914654638221) (lf 102264782405656) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1004413778584485924) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 7305712375291212873748) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3277149) (lf 84122371432581) (lf 84122371432581)) (node (lf 125355399856260) (lf 16107044908) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 108858027147334) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974511) (lf 8117450188125295378468) (lf 1974511) (lf 1974511))) (node (node (lf 10035389081661512728584) (lf 878300893584719896) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 136347495530540) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 7453223270889304653832) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164280) (lf 7305793462074738245692) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 981891933230809140) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1004393985495842824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 7453223273088327909388) (lf 1826911) (lf 1826911)) (lf 2056439))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 221199) (lf 8264952076524132401176) (lf 221199) (lf 221199)) (node (lf 6912925767) (lf 1004423674323501094) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465828) (lf 8560136008302017871892) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 119858847760436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 1098989367538212938) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 9003001990056021557284) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 1008905279020564532) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761433) (lf 801715505831755784) (lf 1761433) (lf 1761433)) (node (lf 9445854497302812360888) (lf 8560181070686570725444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780629) (lf 981902379597906006) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 1044909887320743944) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 8117369110137863028748) (lf 843877) (lf 843877)) (lf 2105597))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 999887088542466190) (lf 100066027552796) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047094343) (lf 1099000916571226162) (lf 7047094343) (lf 7047094343)) (node (lf 16846250155) (lf 1098959680724140052) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 136351925076026) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 1098999263142862940) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662517) (lf 8560172049193664806954) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931262867980292) (lf 14362632278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759972) (lf 981897974504865868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 9002857859474782650376) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558109) (lf 8560235114981610897478) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 100065222246416) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 990868890009985036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 8117459182130410602508) (lf 1990891) (lf 1990891)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3227987) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 1008892084881031196) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 1044957721713770556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 7231925407792333471780) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 13087408144) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 138553095848026) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810643) (lf 6567707497755597504520) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 945853783786258482) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 113262784528428) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 9298167932724164952142) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 990866690986868744) (lf 53332555702301) (lf 53332555702301)) (lf 9445872513900345000124)) (node (node (lf 33537050976269) (lf 8265069165716397735952) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058205) (lf 81370236452884) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 6936714443421567451156) (lf 15638241477) (lf 15638241477)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 121508719730837) (lf 123155503644696) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 1044957720103157796) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 3408225) (lf 83572078723204) (lf 83572078723204)) (node (lf 10847144912192639614982) (lf 100067235512366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344237589254090412032012) (lf 990900776048754758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 8117459195324550135844) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 981891931351760920) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286613) (lf 1080987063388209196) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672326) (lf 8560027915313891016712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775554745) (lf 8560172059089269456956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330320810210796666888) (lf 963877534855512118) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416622745) (lf 1004406080123928584) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 9002749775282748817420) (lf 778319) (lf 778319)) (lf 2023647))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 778255) (lf 8043708241229526974488) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 1004410480452206634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880550) (lf 8117450179329202356244) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 138550545711156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412365) (lf 120952655151184) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867109) (lf 8117450189224807006246) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 8265069185507607035956) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843353) (lf 9002812823478508863496) (lf 1843353) (lf 1843353)) (node (lf 16980599027) (lf 945863679390908484) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 1008926174237950042) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109979) (lf 1099000913752653832) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 7453331359479384997900) (lf 942183) (lf 942183)) (lf 2105585))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 2214797329) (lf 117658213859356) (lf 2214797329) (lf 2214797329)) (node (lf 5436383241) (lf 1004411580903374904) (lf 5436383241) (lf 5436383241)) (node (lf 138554573144292) (lf 9003056024455457079316) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771370446980) (lf 3416479) (lf 85771370446980) (lf 85771370446980)) (node (lf 11745419407) (lf 14630469708) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192721) (lf 5460866824533992112136) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114405) (lf 990885382684540970) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876947) (lf 15033720928) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1008926169741606988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191345281055680184474) (lf 9002893888271801679880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619388) (lf 990902974870585418) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1044957718492545036) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 945832893065330700) (lf 1990819) (lf 1990819)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1351843) (lf 8043744272225569259548) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 1004413780731969604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 9002812838871671652388) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 136355548954736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832787653) (lf 7305577260705321746440) (lf 14832787653) (lf 14832787653)) (node (lf 16577880279) (lf 846777890384609336) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 138551552344108) (lf 5838659591) (lf 5838659591)) (node (lf 1107986675685179542) (lf 8855446079352376918102) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839366271999406604316) (lf 8560235080896750436360) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 1056863)) (node (node (lf 85835946946058649289785356) (lf 8265123208911926280208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429913244) (lf 1004423673115541524) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876133) (lf 8117306064141126238228) (lf 1876133) (lf 1876133)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615939732) (lf 810731499300421656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1004403883113906214) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 828743700665794580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3514795) (lf 5033271307) (lf 5033271307)) (node (lf 819750800901554310) (lf 131953073193006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 1098987168514957382) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 8117477209723059650596) (lf 8255332403) (lf 8255332403))) (node (node (lf 720655664502898824) (lf 107212853051420) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 819754093328646196) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 7231889363602151653384) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 945859281344397372) (lf 17249018101) (lf 17249018101))) (node (node (lf 84122774184073) (lf 927848738104918074) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 1004411577682149384) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 6789167508031340363788) (lf 1827023) (lf 1827023)) (lf 8658067569))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 1319055) (lf 9150566928849641881624) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 1044957720505810986) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7748524305053594992660) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 3309941) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898341) (lf 123157516910646) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 134148203995216) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681396) (lf 828755795293700138) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 134702859493557) (lf 9298140896832749518900) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 828737103596027912) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8117513256112264724548) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 1135030262339436640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 1004406080392364044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925349) (lf 9002857861673805905932) (lf 1925349) (lf 1925349)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 1477224662940811272) (lf 1099000916973879352) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16913350884) (lf 6789167521225479897124) (lf 16913350884) (lf 16913350884))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 1974447) (lf 16912449612) (lf 1974447) (lf 1974447)) (node (lf 12470512453668972421186) (lf 7231754255613330292744) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 846774591849726002) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 1135030259721961548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 8117459179931387346952) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 1098993765584617552) (lf 16980599005) (lf 16980599005))) (node (node (lf 1286173) (lf 837748699420786704) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 1004396185324437524) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852597349) (lf 8117513225325939146764) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 1351717) (lf 12080021548) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1004418178778546244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7231970443788607258660) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 1008913528579162128) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 927840484519739436) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 8117233999950018412552) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 8560172056890246201400) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 107214061273134) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136309) (lf 122606687084582) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 6051198665889813790732) (lf 16980353243) (lf 16980353243)) (lf 974959)) (node (node (lf 85837127663780156267462668) (lf 702645109854011416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548473) (lf 1099000914557960212) (lf 1548473) (lf 1548473)) (node (lf 1892455) (lf 6567806583544469602324) (lf 1892455) (lf 1892455)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 270363) (lf 1134990677302935576) (lf 270363) (lf 270363)) (node (lf 15369543813) (lf 1004413778718703654) (lf 15369543813) (lf 15369543813)) (node (lf 8121098345) (lf 7231970434992514236436) (lf 8121098345) (lf 8121098345))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 102266661453876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1098968476817162276) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 107212853313564) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 8264979113515059462196) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 8117333079141820743688) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018089) (lf 8560280145480326545468) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893321) (lf 981897981551394894) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 945830694914506760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 765688907835981836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969249))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 1826971) (lf 9298275989428408090648) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1004411580500721714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925291) (lf 8117477200926966628372) (lf 1925291) (lf 1925291))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351112876580225036) (lf 12482871354) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583965261) (lf 1044957723190165586) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 8117414162626811232298) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 12483584058) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 8265123229802647207990) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 7305757404690416893960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 945864778902536262) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107127819) (lf 702640711807500304) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504365) (lf 1004411577950584844) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 8117450174931155845132) (lf 1925351) (lf 1925351)) (lf 3293443))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 1319065) (lf 810733699934355484) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 1004413780195098684) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 8560054952304818077732) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 107214463729699) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 8117450195821876772914) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 107214061027372) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 8265123242996786741326) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 7748542312855034740744) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050813) (lf 8560280157574954451026) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537051025421) (lf 927820693310636048) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 882786897200971796) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 9003056020057410568204) (lf 7852564517) (lf 7852564517)) (lf 3293461))) (node (node (node (lf 1140924421) (lf 3440987) (lf 1140924421) (lf 1140924421)) (node (lf 10773348927598900822020) (lf 13825065004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 1044957722250641476) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723024) (lf 9002857874867945439268) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 113254932774956) (lf 64325255864371) (lf 64325255864371)) (node (lf 2007237) (lf 6567779555349635563528) (lf 2007237) (lf 2007237)) (node (lf 70926621122665) (lf 945857082321141816) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 878304193998700596) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262908980) (lf 630578720997998600) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101304989) (lf 6567779557548658819084) (lf 15101304989) (lf 15101304989)) (lf 2105595)) (node (node (lf 103914386186381) (lf 10200907800) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 1004406082002976804) (lf 2105533) (lf 2105533)) (node (lf 7047274535) (lf 9002776801278559600660) (lf 7047274535) (lf 7047274535)) (lf 3490079))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 121506840682637) (lf 10201169944) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 90166329475108) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 801722102901522452) (lf 15638257863) (lf 15638257863))) (node (node (lf 684626317392527492) (lf 3342685) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 16643981356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132727140365) (lf 122608834707526) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248952553) (lf 8560172045895129923620) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035389081661512712200) (lf 89620398833688) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 1008919572671741996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269451923604) (lf 738665111048454152) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710259417144) (lf 7453367414664683094076) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 1008913530995081268) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 1004396184519131144) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 738667310071709708) (lf 794719) (lf 794719)) (lf 2056431))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 188431) (lf 9297969744653746339864) (lf 188431) (lf 188431)) (node (lf 5839052807) (lf 1044957720237375526) (lf 5839052807) (lf 5839052807)) (node (lf 1117024664621465828) (lf 9002857866071852417044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3441009) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 123157382692916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 1099000918181838922) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 9003056033251550101540) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 1335340) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 1080962874132234292) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950551) (lf 7748434226463977652232) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 9002902928456405270596) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094446217) (lf 1008923975214694486) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 1044957718224109576) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 828739302619283468) (lf 876645) (lf 876645)) (lf 17249018097))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 1004406083345154104) (lf 5436399625) (lf 5436399625)) (node (lf 15772246187) (lf 8560235087493820203028) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 1099000919389798492) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028069) (lf 891806190077001770) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931263069331460) (lf 14362894422) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424759956) (lf 1008919572671742028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138003407855819) (lf 7305793433487435923464) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 9002956972751445442630) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698127515) (lf 102264245534736) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 990868890211549196) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 1116978477548535836) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 1099000917242314812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 7305712384087305895972) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 89619861700624) (lf 11745239183) (lf 11745239183)) (node (lf 100617462112403) (lf 131956428636256) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728709) (lf 6789068426640514777096) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 990889780731052082) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 119859854393388) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 8265123247394833252438) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 1044909887320621064) (lf 68725987057693) (lf 68725987057693)) (lf 1056891)) (node (node (lf 51129237020685) (lf 8855364976076177129488) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091061) (lf 122605479264276) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 7231862348601457147924) (lf 15638241445) (lf 15638241445)) (lf 3473689)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 121508719730829) (lf 131951596797976) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 1098968476817285156) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 6936804515414115024916) (lf 16577781959) (lf 16577781959))) (node (node (lf 83572548509830) (lf 3440993) (lf 83572548509830) (lf 83572548509830)) (node (lf 100617059360903) (lf 11677564974) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052440094493458444) (lf 1004423676470984774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7852679251) (lf 8560181053094384680996) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 1008913529116033048) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 1135043453861691436) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104422856248672278) (lf 9002749773083725561864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 891816085681651772) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598996) (lf 981891933365026870) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 882780300131205128) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 6272640659568023879692) (lf 1843423) (lf 1843423)) (lf 1958111))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 8265069170114444247064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 1004411579963850794) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880548) (lf 8560172037099036901396) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 102266795671606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523155985) (lf 122610311200848) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867061) (lf 6789203553321033809962) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 8855364995867386429492) (lf 134702322573461) (lf 134702322573461)) (node (lf 2039961) (lf 7231952413996934955016) (lf 2039961) (lf 2039961)) (node (lf 16980599019) (lf 990899676335702084) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 1008926176385433690) (lf 10805780617) (lf 10805780617)) (node (lf 138001260044443) (lf 666609717040283660) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 846753701128798220) (lf 942187) (lf 942187)) (lf 2105569))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 6509830169) (lf 119857237147676) (lf 6509830169) (lf 6509830169)) (node (lf 7046995977) (lf 101161445752888) (lf 7046995977) (lf 7046995977)) (node (lf 138554573144292) (lf 747687703466000420) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771571798148) (lf 3506557) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040452263) (lf 15033172044) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 6051162634893771505672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905641205941) (lf 1044928579018293290) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1135026961187029068) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 7453376393276635529224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1044946171204337738) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 136349106503696) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 1098955282677751820) (lf 68723570745373) (lf 68723570745373)) (node (lf 1597603) (lf 990868890010124300) (lf 1597603) (lf 1597603)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 1368227) (lf 9298140883638609985564) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 107758515519556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 6936804524210208047140) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 89619861962768) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 138554572243056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787605) (lf 7453151213295266594824) (lf 14832787605) (lf 14832787605)) (node (lf 16577880247) (lf 9002857885863061717048) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 878300895061114926) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 8855446081551400173658) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492372788972978204) (lf 9002956938666584981512) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 1056831)) (node (node (lf 85837127537679366701088780) (lf 8855446040869469945872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1044916484390510612) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 8117414157133615939724) (lf 981868287690637336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1004406082137194534) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8117396136133673811988) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 1035927981531652258) (lf 136351119769646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 1099000917913403462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 945846087204864036) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 837768491838160948) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650887) (lf 7305676339897124077576) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283577) (lf 990895278289190972) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462613) (lf 123156241842252) (lf 101715094462613) (lf 101715094462613)) (node (lf 33539064487979) (lf 1004413776705437704) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 6936741460621285212172) (lf 1843297) (lf 1843297)) (lf 8658067553))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 1826977) (lf 9298140881439586730008) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 1099000916034355242) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958123) (lf 8117459186528457113620) (lf 1958123) (lf 1958123))) (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 134155384815696) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316468) (lf 9002839863767970807850) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8855446060660679245876) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398278219) (lf 8560117987306438590472) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 9003002007648207601732) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 882782499154460684) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990885) (lf 7305793435686459179020) (lf 1990885) (lf 1990885)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 1319069) (lf 138548935098396) (lf 1319069) (lf 1319069)) (node (lf 1477237857751449608) (lf 882808887433527356) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16913400036) (lf 7231889378995314442276) (lf 16913400036) (lf 16913400036))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 16174669969) (lf 123159127523406) (lf 16174669969) (lf 16174669969)) (node (lf 12470404365078690807826) (lf 7305541231908302716936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 8560136024794692288562) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 16644595832) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 8043744299713359953998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 8560181037701221892104) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598973) (lf 1044956066809086032) (lf 16980598973) (lf 16980598973))) (node (node (lf 15944730714125) (lf 79169937834000) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734476825231388) (lf 1004400583371014164) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7047258181) (lf 8560235083095773691916) (lf 7047258181) (lf 7047258181)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 10773132750418740527108) (lf 12214255660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 990899676537126980) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 846766895268331556) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1008905279020367916) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810629) (lf 8559955857719852957704) (lf 1810629) (lf 1810629)) (node (lf 9150697582724241866934) (lf 891813886658396216) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 981891932828155950) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136281) (lf 122608834625599) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 6789068428839538032652) (lf 14832853149) (lf 14832853149)) (lf 974943)) (node (node (lf 85837127663781805736230924) (lf 8043483061248158040088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685090977) (lf 1004393987374891044) (lf 12685090977) (lf 12685090977)) (node (lf 7449944167) (lf 6789167512429386874900) (lf 7449944167) (lf 7449944167)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 1204363) (lf 1204363)) (node (lf 270351) (lf 8043564126041450856472) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 91265841102886) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 7305757411287486660628) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 12080218164) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1004423676739420234) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 8117513238520078680100) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 927848736091652124) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740197) (lf 927840484519936052) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 8560054936911655288840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 9003002003250161090620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393367) (lf 1008919577168183374) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 1004418174752014344) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 8117333081340843999244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050873))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 1237135) (lf 10469343260) (lf 1237135) (lf 1237135)) (node (lf 5436399685) (lf 1004413779524010034) (lf 5436399685) (lf 5436399685)) (node (lf 16040943819) (lf 945837291111841812) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1098993765584724050) (lf 5436448785) (lf 5436448785)) (node (lf 16712114419) (lf 8560136020396645777450) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 13087752250) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702859460773) (lf 8265069188806141919290) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608357357895706) (lf 846751502105542664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 990900775847329862) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 9664036880) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1004413776973873164) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 8560172032700990390284) (lf 1990887) (lf 1990887)) (lf 3326211))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 58829979623499) (lf 103360469008444) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 9002776810074652622884) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 878285499884830736) (lf 5301723143) (lf 5301723143)) (node (lf 32439284441139) (lf 123159932829786) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 8559919828922833928200) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 8560172053591711318066) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 107214463729708) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 9150566958536455831630) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 8560199052099731406856) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549853) (lf 9003002015344788996178) (lf 16980549853) (lf 16980549853))) (node (node (lf 18143888187405) (lf 1008885487811264528) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665309) (lf 1004410478975811604) (lf 103916399665309) (lf 103916399665309)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549)) (lf 3326229))) (node (node (node (lf 1677860873) (lf 3490139) (lf 1677860873) (lf 1677860873)) (node (lf 88255274414894044026257412) (lf 14362001452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 1098986069003329604) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323209296) (lf 7305793448880598712356) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907356971112272592904) (lf 89620398571544) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 117653516156972) (lf 33538661834789) (lf 33538661834789)) (node (lf 1613973) (lf 6936714436824497684488) (lf 1613973) (lf 1613973)) (node (lf 66528306077753) (lf 990893079265935416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 107214463926324) (lf 14429642887) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 1004379691844468744) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218653) (lf 6789140486433576091660) (lf 139103322218653) (lf 139103322218653)) (lf 2105591)) (node (node (lf 121506572230797) (lf 95667712540696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 882795693293994020) (lf 1515681) (lf 1515681)) (node (lf 7449927719) (lf 6789203541226405904404) (lf 7449927719) (lf 7449927719)) (lf 3522847))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 155659) (lf 155659)) (node (lf 103914386137229) (lf 113259898847256) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 122606553006116) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 8117369114535909539860) (lf 15638257831) (lf 15638257831))) (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 16912449580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 945864779774967878) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974505) (lf 9002893903664964468772) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 107212584878104) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 1008926169741606956) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 7748371176069194350600) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 882808886426894396) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18143619751945) (lf 1080971125033140276) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 1004400582565707784) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 8117306059743079727116) (lf 778331) (lf 778331)) (lf 2056415))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 516119) (lf 981868287690899480) (lf 516119) (lf 516119)) (node (lf 47834057990151) (lf 1099000915765919782) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582820) (lf 7305793440084505690132) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 129204361715851) (lf 131953475846196) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 115455096930384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8117414160427787976742) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 548908) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460787) (lf 1135006070465986612) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711868569) (lf 8117369107938839773192) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 909834882237677636) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 1008923977362178134) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1098953083654234120) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 9002839847275296391180) (lf 942181) (lf 942181)) (lf 2105593))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 2214830097) (lf 10469605404) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 882806688410271800) (lf 7047012361) (lf 7047012361)) (node (lf 16980517099) (lf 8560280123490093989908) (lf 16980517099) (lf 16980517099))) (node (node (lf 79174300680324) (lf 3375485) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452175) (lf 13825065036) (lf 11745452175) (lf 11745452175)) (node (lf 6510223377) (lf 1099005860212703327) (lf 6510223377) (lf 6510223377)) (node (lf 16980582645) (lf 8560181056392919564330) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657363) (lf 14631067738) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 981902372551442508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003407790235) (lf 882780299124572168) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 9003056051943247773766) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 9664299024) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1004423672578670604) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 909804095912099852) (lf 1925283) (lf 1925283)) (lf 3244301))) (node (node (node (lf 11208302727) (lf 3293523) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 1134992876326453276) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 891820484734795844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 801730898994544676) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 107212047745040) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 136354475212896) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007251) (lf 6936642379230459625480) (lf 2007251) (lf 2007251)) (node (lf 16712130775) (lf 1098976173398556722) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 123156241842220) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 8855419057754612645974) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718491165) (lf 1098953083654373384) (lf 68725718491165) (lf 68725718491165)) (lf 1056887)) (node (node (lf 51131384569877) (lf 8043744265628499492880) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1004418175557320724) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 7305649324896429572116) (lf 2007269) (lf 2007269)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 6936696433977169445004) (lf 136349643374616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 1099000915631702052) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 7231952420594004721684) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572548509828) (lf 3473761) (lf 83572548509828) (lf 83572548509828)) (node (lf 127005875364007) (lf 113261375242286) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094493409292) (lf 1044943972181205062) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7852679219) (lf 9002902910864219226148) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 10940022812) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 810743595539005486) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 9002758780282980319240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 8560181066288524214332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428896601853558792) (lf 1008913531129298998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 1004410478170505224) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 8117315066942334484492) (lf 1827035) (lf 1827035)) (lf 1153058960071049438))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 1319067) (lf 9298086838244058185752) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 93464864358442) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227))) (node (node (lf 42332338626571) (lf 3178869) (lf 42332338626571) (lf 42332338626571)) (node (lf 1053944578863022218) (lf 12214435894) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223439) (lf 127550328922192) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 801734197529428010) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 8265105214304626065460) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950489) (lf 7305739390291907379208) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 1044942872669454404) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 1080987068958376032) (lf 12416458905) (lf 12416458905)) (node (lf 846779546229620890) (lf 1004384090159480844) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106994141370981130044981282) (lf 8117414146134136815628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 7047094281) (lf 1044936275599810616) (lf 7047094281) (lf 7047094281)) (node (lf 16108044516) (lf 8117315080136474017828) (lf 16108044516) (lf 16108044516))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 16107044940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 6272523563778688778248) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 8560235099588448108586) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312403) (lf 16107462768) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 1080987063388209228) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 891787498379329544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227422780) (lf 990907372917112912) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698373275) (lf 138548129792016) (lf 14698373275) (lf 14698373275)) (node (lf 11658617006051033448476) (lf 1004392886789505044) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8929278100447367282850) (lf 1044912086343876620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 9150593952646429409308) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 122608700489796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 828752496758816804) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 107212048007184) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 138555109113976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 666607517010395144) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 7305793459875714990136) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 878301994572759086) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 9150593986731289870426) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 9003001974662858768392) (lf 15101305051) (lf 15101305051)) (lf 1007735)) (node (node (lf 85837127663781805736280084) (lf 85772107743256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1044957719029415956) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 1008889885857513496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5167947781) (lf 1004410480183771174) (lf 5167947781) (lf 5167947781)) (node (lf 8121032807) (lf 8560117993903508357140) (lf 8121032807) (lf 8121032807))) (node (node (lf 5033287691) (lf 3162467) (lf 5033287691) (lf 5033287691)) (node (lf 1035923583015338118) (lf 138550143057966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 111057050402890) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 990882084149657636) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 878300893853155356) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299813) (lf 7600896326860307644468) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430036119) (lf 765686708812726280) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 1044938474622943292) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893333) (lf 123158389325900) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487963) (lf 74773166686216) (lf 33539064487963) (lf 33539064487963)) (node (lf 12987084341976450695248) (lf 7231889365801174908940) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658034801))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 1269911) (lf 9150593950447406153752) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1004406082942500914) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056427) (lf 8560181044298291658772) (lf 2056427) (lf 2056427))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 136351656640566) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434513) (lf 1004423677276291154) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798452) (lf 7231970447087142141994) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278171) (lf 9002839845076273135624) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 9003056050843736145988) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 83572547584016) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 1004410478438940684) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876163) (lf 7453367388276404027404) (lf 1876163) (lf 1876163)) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 15100813469) (lf 810733698323677212) (lf 15100813469) (lf 15100813469)) (node (lf 1477237857751433224) (lf 1004410481660166204) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1957999) (lf 765702101975515172) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 1974417) (lf 131955220676686) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 630578719991365640) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 9002857882564526833714) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268876933) (lf 16912769148) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 8265105228598277226574) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9002902895471056437256) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 1098999263142838352) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537051025429) (lf 1008885487811002384) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 1004403881905946644) (lf 12685107381) (lf 12685107381)) (node (lf 7047258149) (lf 8560280119092047478796) (lf 7047258149) (lf 7047258149)) (lf 3195157))) (node (node (node (lf 1140924423) (lf 3359067) (lf 1140924423) (lf 1140924423)) (node (lf 10773348927599370608674) (lf 12482723884) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 51132727140427) (lf 1004423676336767044) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657395039200723048) (lf 8117414159328276348964) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 44531361898509) (lf 878287699444989976) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 1080962874132037676) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007261) (lf 9002677715489687502856) (lf 2007261) (lf 2007261)) (node (lf 2039929) (lf 7748524324844804292664) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 122610311200831) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 666609716033650700) (lf 139103053766813) (lf 139103053766813)) (lf 909407)) (node (node (lf 86322065875085) (lf 8264843990133075312664) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248526521) (lf 1004400584444756004) (lf 17248526521) (lf 17248526521)) (node (lf 7986815079) (lf 765693305882492948) (lf 7986815079) (lf 7986815079)) (lf 3440927)))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 1335435) (lf 1335435)) (node (lf 778273) (lf 810731500911099928) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 122606687223846) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 846758099175309332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 32438747504683) (lf 113261777895476) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 1044946171204460618) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 8560235096289913225252) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 981870486713819164) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 963869282075770932) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843415) (lf 9002776794681489833992) (lf 1843415) (lf 1843415)) (node (lf 17249018041) (lf 9003056046445689634876) (lf 17249018041) (lf 17249018041))) (node (node (lf 88520954912905) (lf 1008919579315667022) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 990866691188293640) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450596896) (lf 8560054939110678544396) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249050865))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 1826967) (lf 95667980976156) (lf 1826967) (lf 1826967)) (node (lf 7047012421) (lf 1004423675128807474) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 990873288056635412) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3473785) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 123157785346106) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 1044956066809110620) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905641320629) (lf 7305793452179133595690) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931263069331474) (lf 1335372) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322458773) (lf 8855419042361449857082) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 8117414143935113560072) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1044943972181082182) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 95667175669776) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 76972189941772) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 891789697402585100) (lf 1892547) (lf 1892547)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3162451) (lf 4764917767) (lf 4764917767)) (node (lf 15100813457) (lf 8264952078723155656732) (lf 15100813457) (lf 15100813457)) (node (lf 50032947060747) (lf 1004418178241675324) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 6789203550022498926628) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 131956025983066) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 9002893911361545863218) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 107214866432044) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669479) (lf 8855446074954330406990) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 9002920909869565952008) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549821) (lf 9003056058540317540434) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537319477269) (lf 1080943082922934288) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 1004411578487455764) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908965) (lf 6567779561946705330196) (lf 1908965) (lf 1908965)) (lf 3375385))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 98967120789636) (lf 14630469676) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458688525) (lf 1099000917779185732) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200673872) (lf 7453367401470543560740) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10035389073414974177288) (lf 107212584615960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 123151745384492) (lf 33538661834773) (lf 33538661834773)) (node (lf 2007189) (lf 7231862342004387381256) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515496) (lf 1044936275599687736) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 927848737702264884) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058262892568) (lf 1004384089891045384) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 16980353181) (lf 6936714439023520940044) (lf 16980353181) (lf 16980353181)) (lf 2105583)) (node (node (lf 88521223348365) (lf 98966247473176) (lf 88521223348365) (lf 88521223348365)) (node (lf 2105529) (lf 1004410480049553444) (lf 2105529) (lf 2105529)) (node (lf 6912794663) (lf 6936777493816350752788) (lf 6912794663) (lf 6912794663)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p26275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136620584d88b3716142cd45978b0a165a2ccc5850b31415e1379056a09f163c8274f978b1e3e5a810c26d204140461c5901084ff09ac13f4fdd849e3f72802c63320093f5e2088fd688db10442364fd98d4a3f627e6c4111f993eb62028fac9f5709c47d54fc587da3f127bfc26b1efd3f462088fd09f8310347e04f9d881a3e727bbc5771eed41860258f86850309ac14044a78b26129a154c26f05510ab613782ac855709bc155441d881a10722a4c58f0a9111ce208847288d710442354f6f84e23dba250c5930941127e2c9849e894b164c252429984da0a6214ac26d05290a6e136829a855f09bc15742e984e20ba2176c27105d9138620984e0852709b41494439881e10e228ec5910a390bc613882f085d709c417542ef84e20bba158c26f056110ee207843a886f103c21b4433881e10ca21ac40f086911be208846e88e3104423845518b1e15422a6c58f0a99152e2c7854a8a9f163c2a74f6b88223daa2d0c58d0b414136207904ca05317ac7e3500b84de402a2e6c5cd20510cfe2f7833ea00709ac801421984e2086282fc18d20bb22343f1c8bd0fc50a5e30882968feb1fd411648199032230c45786b490e720944498872904722f4411505b8386083a142c293052a002c2d88284a0b3210c4595057858e028c15650558fb622ca829c60f0c0e1c8a828c6470c92173a827c1cd1f2d413603986110875412e13887310e560bc2076c0ed01d20092824c5bf00363f4a823c17306d1411639785770ec5410e13586071f06002c14c5041839a0384121503f8bbe18a23f8c83b0fe140f612c81b2a0771cc41d8459f8b0a167a81cc6070c5140de330865f0b9d40d60b98364a067223445dc8bd117534fe6a08cdd03c633d2665cd3f2066079c0f48ccaa06733cc0f18cdaa063181c3124d3f99ce33440f28d3ea05f019c01f8084a05b0b14155502b8be23fd2047c045011d3a9e6f88d8f03c63a9a814c5bf00360a62813c22f046e06ca407c839101d409611a823f0365408e80f902180ce0a6280fc60f0c161e3a16fc26905bd407612881b2a0371cc41d94fc38f3e3f0a80cc7a30801405e2f58f7c8f87221c3e15015807e069c045501386d605cc0bd808aa023096c1f2840085870354161500f8e620ed2806c1c30429402e32280ab055d40263c886ad0e990a1e13585ef06560a1a150c26701220a82803c26701220a92794c485090611e4794500584ce02641524ffd84d63ff2421c8871085400e2f8804f0509400608d803706363e9c7ffcf9f02811f6e44387da84ff011c13f4ffd808e0a1a7fdc5e70ebe1b5a7fcc405090e07947d68fbd1fef21143eec8390fb93fd60278f7c9fe716ec2de873c9fe316cc2da873c9eeb18447ba4fef8bbe181c06644a38b1a039c2514fed8f5a09842004feb8f5a16827f4c65b0cf53f762c2879b0996167219fc26b067e3f727f3c80d0ffd3f967f087d48e3b103c2c9859108751c3e387871d0f1d3f8e04c82a29fc3230c40c4fdf84d60cd47eec04b05093f6e07381129fb304cc270435387de0d4a14bc26d00e60b3414b446d814211b27ebc1c5038211b20bcc59102f200940df8242902b234c40a41ed8b0a16740f68fd591161fb646587ec819b1cb439585ce8193032400680cc9fa709b414b4fd1814211ba7bac26d1ee93f3e0dc853c9f2b164c0788f949f9b02842384fcb8bbe18e43274891912622427e4c5e51f8f011c7be4fc58e5206f41cc47398e723f0e32f878e9f83013420e4fbf8d8e1d8a10cc6a502660bb210bc217045e08627dec3070232050a7ddc5d704f53ee6398878e9f6f21ac46987de9f6b00f408680c69f67098c18b82b304f9106620284189f63060c0a04faf8406212e08580c2833f212c461883c8327067c0c982429f5b176401c84188d0b1a14340878e9f571a8c39d82ee9f53046c0a14fa78bb60c6c13e4fa5849208b42cd87f311a622227d1c40b0d1a046c26c4fa182863e7e40187d991421f627cec04908393e6e0b386db03221c147ccc7e7112623027cbc72f0a993dfe2f28280811f027c061408d811e002c0464a2b8e1a287638d878e913b104432280ab08dd0a0e39c83b08247027c16282ac81f30494091824280f3033c07a80d700f203e406a8f7f113a00b4141802b004e37a406380a1013a033410484f102aa301c7488e971d2a152c29a8a2b1f2a287244ec28311393dfe7bf828384d6009c2f582829f2b19bc2514f938b2619bc2534f918b26128a7c7c7790cfa234446988a29f1b230c4254f8b8bde3dea7c4c02f005236e2406c8c310192276017802d1d0105d60ba824290cb209c1be47b98f7221923d9c7b31139211e3d988469f0f09ac19a827e9f0b213445b88629f0717947be480b918a202a7c0c26b04fd3dfe01680291b093df613582829013230c4044f7b84d60a1a3e8c1050cab223c0bec8a90fa105e60bc817d0049194632a85b30ca13de60bd8177004905be0b8816f00493dde39781c50a993dd603982989ee720b446988c69ee3223c3dfc7bf114e19ea7b7c31f024e0bb27b6c231046e08527b5c1c1038a11c27b2c2330472085213cc26304f10bd67b28f6b05ea0c247334f6b9da60bdc73a4f69898a12c45a24f67897212f425489e29ecb3b4473782fd1dd53d8e7b18f65005200b46b94f659ec6337c0198cca9ec700ac01880371999) (q (ReplayFast.packedGroup 6 0x12542cf514d839e1cec2a6474d8f2a1d328a5c0e101c600928a4c1c1037e451e0418081004945160db91438e4e0e62468c26111a145062aa845b09563d2a879c24f096a43ca89fc24f098e167a1aac6e102da0d5289ec3cd053e434a89dc16722731b6c286513785b61a9c1a451358ee619d2899c2490372156484cd0990b353fae12485651fd544c61ba81650dba0d52897c5570aca2962896c17f0a3927e62ab89f882631b6c380412d826204b41214a6d8ac2158c2aa8a6ca2571e64861c24d21852cfe3938725167d44a60e18242a1d7070c1da4a3b80fa43aa519ca3b0aae28ca880c2ad0cce4402893c66f01e21292194c32921b9449604f91238c760ab2873c3e121cd448611c905707691efe2b38793049212fc86a87bf1fd518ae31585b10c59447e05982470982446a88ec0d7048e12d488dd0d50caa0402878c79b049e43c288cc14b02ae00923fcc7f9020141ee127907b0205445e01e80c2a22b179c36b511380ae0a2a831c07d03212d4632182ae94df04ec12281ee94cb2994537856716a129962b2856114c93eae1778fab0d4a153224ac49510b32164447474d8b36418c3a6511189c214127f5c7951fd5443e26d87830a99443600b8160a0ff41fc0f550c9a192215a885c1c9048544262a7910784723e42882c7f103e11efe44787710f7d3f8e02b85fb1fc5433e12b90cea20700fc7f78024a20319147c850ff8c1a10e287ec25f21031e8484050fb8bde0a0287cc0cf0f7943de437888ca1eb195486b487990f2222a854c2570f5242a2879c0d7020143c632c80d70fa543be43588890b3d05e60608178a1a306dc86850ed837e070401250d1878a4342875c165032143a60e282148ff305f43fc50e78386403a822d04509e6084a872c52b0119438e375878e8d3f1a7c3c750e18cba0b0286fc255201943760258f7aa1b71ecc40050d98f5e1ffc13e50d781aa040286ac5650f2a1672869c1b721a31c9c1cd50cf8f521682866c63b055505d62c88174a197054c0a3802491332264864c86f0a1d15f63d0857ca18f01f408150c5849e01f4861c59f20ba0642860c807108941f603e907ca17f08f40d950bd81be125a85dc73b0aa1426e12484cb01623f7484d888f044605f408050b9884242de370816d0a1d42d602280c4919f1fb43fa47f18fe2233a834c1f120d20402859c17306d542c630390af80ce3f4a856c7950ac23faa841c7a9210542ae0d8808ca15315ec2d050a7838a153a852c6110871428e11c8112a1431c9429e509b8492426a84fc25102aa084283cd0790cf541de0e7873b0a9d19fe46688910b3519e633f87690cf115f62be9076a13b01047bd509b9fba42667ea81f0a12f05f40815095a0f219f2849c5e10c514246453867ca11f06dc0f8508d8142032a845c1f11faa1672844c72f0a9d421e32c8421092d421612f85a0a107097c840c5790b4141fe3f687e0a0fb041483dc17d111e167a83cd06f0b3d41de12b85a09e73116c2108f389fd73fac2ce50759fde0222839c7270e9d41c62ce906f912222aa836c607204141ae3028628a0d305f43f750678f722102832c7250a75418e458888aa0831c943a7480f901e1ff2816c04b0bca3dea811c5eb0501400644b88889ff3028c0558f908fa3093c26080b50fa216727f7c06300ca090a7f5c88b1fd322c43a74fe38f761fea7e7c5df0c4922b626587d11fb9226e116889a8fa7040433d87d311593f0e33184a49f7f00540424fbd8bbe40c27ddc0d702053ece0208f809f5f15942cd4fa782661a941774fa58b0a3e9246cc26d204507b612481ec91af1e4c7f448d58b1e4102396c72d1f85234e136902c85870fc416148d18b1a3faa465c26d1fdd23261319000918b00e47fc48c38c663f8a45ec5871f9d22de01b8fa69153176c7d9489384c63eea443c03d1f5d21f601c8fbc90771e747df412384de048a13ac26304e90b061f882c0854b099c15242a384ce0a8a233c40908cd16762c2859c86ab0fbc1aa428b84ca0a2a144c2650511118e204846286a30fbc1a8427b84c609ea13bc26304ed09f6131827c85c309a417044d78816135a215c4070855134e20584d289ab102c26a453d8b0e14f224ac58b09291fde41d87f6906720ec41947e990761fa23e9c83b0fa508b6449822c90b7224c42d4839912621f23f3c8930fcd002641c8008900f20e440347cb90721f2a40fc839103d1eee44387ba8f93221c3e44867910e219a453c8a9114d21664548858902722a4409486f917a21ba424c8bd109122c646588c890f3232c43c48539196214a417c8cb105d20464658810912f234c44b47bd91a61ef243bc8d310ed21ae469886a90ab234c42a482d91a620b2410c8d31041228645088b0910722844414837914220da415c8a11055220645b8880909b22dc42647c7916e1f1a42ec8c510b920a646288288b5f230c2d747af91861eba42fc8c310bd1de646a8778913723643bc489991ae1de244bc8d10ef116be44b85ae8ffb226c2d747fb913216ba116c7fb04591fe63fc822c8fef1ff411647f38fee08b23dec7f3045900263de80088f771eec00447b78f6e00223dac7b500111ec63d880088f5f1ebc004439987da0e621cdc3ed073514ee2c3853a8a171624285450d8b121432287c5890a1d125e2c584969ed312ec7b4446188121182232c40908c9) (ReplayFast.packedGroup 6 0x228426c8fa90d6e1ad40ea81e50f221c943a788cd118e20e4416919b0a7917f60ee802700b6036c418831b08521a3420d80490086013400688c90bfa1f6c7d487fd055e0e7427a8cca8bfb176c38741dd804e016c06d85db10620c6c214868d0836010c00681dd056a17f4464c31b0bb61a340f281430ca61f6c39f88b30d6d1c3e459870e90cf0e4c15745fd90ce1ff4157839305c23f84457870e83bb009c2ed91e50636098c3468043116e23243ff8805100620247f0885f0fb6228426c84d71f521adc35a858702ce07740ea81e50e4a1e4436d886705c20b7c1f6837503221f7c410882d10d61ef444b835521a6143c15f85fd00c20a22433c4f51a4d20c602d80db0bb610a4346841b0086013c0268027001a219c248883105720ad46738ce123fa194c15783df153920c6418827c90cf00340268043085233ec02d80db0bb61a34013827910631ffc42f84d90a6611c467685351061016e06d85db0852010c0268027001a048408d8ce319f6016c3ff827880b7046c026804301b610a4687831119ca0c5c67382f31f1a00340908ce316fe106c00784cf1a361d843ad8cf310ce33b42378471229a0bbc2de869f1a3e198c02d8cf490cf14d44338ba69a3f11bc24c8cef088633aa68dc41b0ca5343e34685db004e00340268043023604846718cfb04fa200c450841b0bb61c3a67dc2b9056a339c8fb8ce08e1f1adc39f86528853036c021804f009a009c007862f0c7210a4090811b19c6337c676870f0ffe3e345d3883189ea33ca387c5db0b8620c41798cfa8853036c31c85c30d1a010c027804d004e003c005870f19be33b413185db012610a43ff883105e6124467dc31705de339c1ce8ce1056a09e2214c5bb0c5e102c42f85af0f5e135c283842923fd20c613e82b50c763382387c70f01b51ff627a8d1a8e1f343c41885db009e010c387862f0d1a102c43487fd09ae108c00585bb0a0e10e418d86390086009c6a6846519f5343e01388310bb60c6c403827a99f713d46a94831809e010c31c862f0d1a340c4188863109a18b45d3c09308fe46f2418c043009e136429a862c8e1f098c133863b19f118b627a8d0889231244182830719bd1246671831b19f5036e02184911abe013c6868263009a33dc08d8ba71752106c0138011001e0034206840b099e18e423885330c5a203442f84d9239e13542d685a70d1634ac8f285cf1a8647e49048d1f0122401c15187af0726036c387816b05de35c417991e7100a1f6c0a181dd03aa08b44188d0e8c5b0034021804f1a1a013467b811b0836009c00787ff1a6e0c0c18a8d2b1a8648243164d378faa050c0f28d368923010c0268cf7004e12442328d3789ea35ba232c0930236079423f853502861f547c6885f08ca16b426c4d0f8d221a541cc44918086124423c8d668923002c00780270086106c0268cf7009e343400683031a560c546a1920904c60bcc1878d370c5a024c5d587ff100a20347c687c9017a02ec0e981e501ea35bc8fa8d1f0c66401c461846308ca0e4c15e84910a660ba40e880f306b20fd4121462d861e34dc18a8d43060634ac1798bab23ce35c4343862c8e1f181c3028d0f00c2355a316c6270c5a16f430082ef07421c3a904c2b51a3e481e31d91f6a40b181421b51e585724792901c5c3055d480608d8d051a06342404981e50a6a136443488630f96213444080b908c212d42b551ff887233aa433c68d0c5e18cc67082af07260e74671830502420b848e78867103947f63298cef0ec2121467951fb862e0ae413e51f98c7647d48a682aea3ef0e7415751f58ec247ba8f9c31903c63ea28f8c72f0a9147be31d8652a3db18ec32751eb858a448a8f4c6ef0b9d479e2eb8278a3cb0c540f18fa104f9478e31c846ea3c3191423851df8f4a1e3a0d7c1af033a090a8eec35705311ec640587b0a3b721a48ecc7dd0281475e379912ca3a7048417e82e123a609f28eac5db0d1e09ec16f91d39fc21ffa8e8c6871f95473e090869509b1025631c865280b71c84311400984ca025402d8008a39b16ac16f51cb801e007406351c9802a031a8c8c03d2321471e00791c5803a03128e1c00f003a032a03fc057031201fa8e0c5b50b86194a8dfc6fd0d6946f629a8464a3771c5c31151b98dee1ad28dbc31104f546d6271854e901f18cc4079004a36716ec32951b18b76192a8d7c5b10b76193a8d6c12705e146ae7cc818ca35318e47e851a78d9e1c8a8d2c6fd1551468e2e186d6a1b7436c30e51a1812202ea8cfc00b0839467608d868d09ad466e1cc9004a333162c06f822ca32f1eec40251958c2201cc14d4f9f806e0c3c0c48f9ea32718e47e65191810e463e00a80c4a31b024c402918b8f9202f28c4c511230f01a421c4fff9ffe09f28c2c80311421ac2099c1330d4a0bc28c1c6390c954606021841ca2ff178c7ce517d8bde3df28bdc00d1ef945e60a090550d693e2e0258f8aa2ef027c1544f9f82823e7c4495175806e45ce0a091719f3e09ea8b7c5110c0a10e28b6ca231442155c512516ba2ca09ea8b4c8a10d69459e13e91658d6a458e4508802a2c30bac17485b5001e3dea8afc68f0d6921ce439850ea2bb195489f515b80823e2a8acd0c104f11a7e351869ea2af384c780831b1cdd455601b8274a2a71ea484251518db61bfa8a7c6db02ce143a24ac24f01ae))) (q (ReplayFast.packedGroup 6 0x14d427f8bef0072046c06e852d107a211442f87dd09b2050409e868b05e6079c7fd8c62918b231466084f9118a33042718bef118a330427a8c7b1192328465d811b19da27c2517c5b1236527c64628cc109ea31ec01c8cc90b1a163c4f88fad03a621142c087dd0ec2050418c8c62918b0ce45e588c518f6247e2f48f9c918b154c4648ca101ba16342c7841508f623140ac8155123e28965918a5b0ab22c8248fccc9085228ba462cc7b199216442c78bef0a0a00e47d684131fb2211462087dd02320c1c0a04339867223142738cba918b13dc27d84ff19822324650853501ba02b411d909f18f600d40498409159216442c7859317de079408d891f14d204f43ea84210f5e324402984348673231419c8cc089d711f420c442986220c34214433989f233242c8858f17de00c45128ce308263f642758339188231ec08c8a1b1f59338e6648bef144a00c465d811b09ea31ec7d688450fba050451cc2f30636408c6054a3582360c4c0a04a259192328423c8cb0918b28944624a2f83523142512c031006a28945f748c59992231427e8a2f09d232ea517ccc918f617644fb883d10be3e344648ca108fe024c06e8ac90d1a14d423084d9239e04546208159035228a42108c90945308fc2c8878b0b264134219836b0b7a0bb2462cbef03ca231463d902b1816176c18d9171028923160f288c9194211fc4628fad1882211451b87dd1976046c09e4a2189d22fba50dd1d91089285e2c79192942b163c2c980ab0c8a11ca4f9c69b05dd10a663189f918150ce62c8858f1fb213b4620830717dd0376214873f067216342c7858103a603744f8c4f909ea138c27b8bef18f632ec66480391f5a046c67140dd8b1e0ce42c684290e7e16040e9859109f213d427184f717de31ec65d8cc9007223242ec811b0d1a04f465087db08fa22cc5e5820d18c614c418c91b881b3036406e87ae885310a427c83388853163c2c988c9194210a451a8a2f08b628a2214cbef06721d743b08cc918c60c64664833909ea138c63d8cbb0072176408d868d14410ce62c6858f198227cc19c8a351472155451443399982285450b8cc10b1a163c4f98429143608d411d8d0318c6084c1e4833913e1340e660858d0b1e27cc21482350476340c10884ff142d340e660858d0b1e27cc2148a1b142e0ccc6938c0b0bce340c1038bef0606310434d87190dad349e11a823b16fa09fc1084d098bde3ff250bca1b07e6342250ac58d142a155c50b4a158b1e2852684ccc113e6349c6818d0917de332450d8c63062e41846054d279a122fbc660858d0b1e27cc0ae84289a1333042c6858f13e610a411a823b026a084c1f18235198216342c789f3085208ec09a82111992340c18d8307181631047fe8a370be21412681c58d0b1e45b251bc5910b1e33824f9ca1b07e627ca519c03b22b21062512c4fd18f527de243841893e727cc3c3878109fe1d8a4fac36d072127ce6318cc10b1a08d411d858f17de084c0f389f713ea15544f94a238da61d8a510c141143f415435b4a1b8f0e1e0450d8a250ec60f9450d8cc918a233042c68a21143e288a510c3131a062fba50fc58f1442155450f4a258f021e2c50d8723199233042c6858f144a28dc5198a110aae1ab45104a379472288c3568a36944b33042c6858f144a10a2619c3e30425286e660858d0b1e286c4f88c330da610a62148d091462159451a4d098ab2157c51c4c33943627c4512c23504760f8c0ae821293e333042c682350476163c5118a210aae156451289f109fe1d7c1094a1b98a233042c6858f05e6349c69b8d0918160c2418782f718c62fbc62082070d36049c5e582ef073a30cc15a8a17142a155c50d4d099982349c69b82f318a217bc68482f31f1534de179858d0b1e10a469b8c0b0bde3ff45e581e521ba2fba69bcd4318a1349e6288cc11a4e34dc6058d43861e13fc5f74d3785e617bc7fe8bcb1f162fbc0f289ee9a4f0bcc628823504760f9c6318215061209fc6054d09846a08ec5f782111ffa342268fc3e70ec5346e4648ca09a1f037c8704d09861e302a143c041050d340e1888b7d181533ee01d8039181641845f74ce39fee04f2564c591159216342c8859319c62d5c25c8cb099db11d46584ce3919232842c685910b1e116c5b284ab196104a609484e0906320c45e54ce188263f6266fc5eb065e0a02665c041202d2eee18d827a97632eec8268bb096fb17ac86e49f98bd60cec86e48c98b1e164c41cc63908d520c62c88593089a10fc5be8bbb0ffb01a421a470f8e76073c1da46938d261c9c170462d8ac21c04819859a8bfb01cc852446587be406a214c9f513f227da20dc79f1f71077611790a281b70bbc178836b07060e14298405b8092010c027804d001e003426780db0d1a10a402d8cdf023607741798491063233f427a8d0903ca106c17786a308ca340c23784710a66153426c822f1ed6218c4408d051fb612144dd84c70ad511960278043009a337c27a8d090d1a009c22c847f2401106e68484cf073a453467c84711a0614d431984d91f0a2e9a0eec04f0086013466f811b0d1a106c013800d03ba340c238853309b221a43ee8fa903ca34242b9865283bb013c021804d19be009c232862c80b7036c346802704c6176c02d8831063647940ee82db0bfa0ad445b87ff100a200c406885f0fb6) (q (ReplayFast.packedGroup 6 0x16342c78075007e069c05c86f90dfa2d2c513912b031e124c3ef886b0a1d02e635786b50e860bcc0b081d3017215ac214c4b501ae41ea08fc5ad017a21340148487006a00242ea8419107a217c29a84d9023e134c0b481151f1a024c23088411106228442287cb015a08d411d8583085200fc0d387c50d5e1ad43a182f302c2074c10a80b90ad612d406b824f0b3e22243de89f916e11f160d3868b8b1a16443454429817a21340148487006a00242ea8419107a217c349844d170e0ca45c04029801216342c88c6b18fe00a437b86fd189206a429840db8b22164c2fd85f900a7305c8268c68805331fc2748c730a6a1a3400485d308fe024c3c0878b143e1c8c0148c69088e17e45c789bb182e09940308053187210a401989f117fd014e4dd8c1704ca00fc0d48093015a08d411d8127063e05840e9821501b616d402982e90f8a42740198bfe80a710241c9839d21ba014a3e2c34d011a03d405c87c510120a2a06dc127063e305c1328409047e16342c8878b01b60e4c1ce8f8100a730ac5ff82b5101d00a60d484e918e614d404980ad047e16342c8823504761e2c2c78593209a10cc21a8c170b6216f40058053002e01a41328b8f005210a461c831f01b6058410a8fdf073a29fc5ff82b5185510a62048693024210a250fc58d0b22163c2c98b5d16d214c42108159029606a46348aa9189228a417d8c3893e300fc7c349bb807e0694462c067011521fe2c88593184e413464a41298b22163c094487b824e0bba426c00909fa31dc2248cac90672e8409e8c8c865317ac194481f8b22164c2fd85f90f6f308c8268c8c8e3b18ec326432d8f3641e205ec0ad001208d411d84ff17d62f84108847f01261c743db881f09de2f742ea803513ee20f442287cb017a07a41968bd8903f2fac0568235047608445f385350b1a163c52c8b0703d244bc5ec875f16111ede049847f05e6207c42f8833179e175c01987b7100a1f2442180bd083207a45ee8bd909de0c9c5f3869317a920ce40f885f06562f5434984e717cd207e179809308fe1f143ff87b7179e0cf45ec81e9017a00d427d8bdc8f6f175c019827c8e3b13fc5f080090e3a1ffc41e87b7103e0bcc19e8bcf0066224a40fcbeb015a08d411d82110f6e1d7c2f383eb0726139c5f3881f17aa0e745e982b505022f3a40fc53502421a548e7886910c6207c42682e1174e16944198bcf05ee0fcc5eb48339ef6009c02789f717b91ede2f387b68e3b179c38e87b797b20adc15c8bd3179e0a0431d85e70f0e08ec19583b322f60aba38ec5e7015a08d411d821117c22fac3af832d067a2f3c15a91ef17a51a4e29a91ce865b1d7c42f8f8d07d6139c5f38535174e473c3198bd5073a2f4a06ec69b024e0cb417740098d2631ec00480dd030616342c884ff17de14c438c8c5103122e943db80690e391ede2c8869318f6164c21a871d992210f4658469389f6002229dc68d143e3ea2004c53b18f600244648ced194114ee65880090a762f2c23c8d1a8a7700242c7859308da328423b84f5198100260048c7b0a7613d466084e5197632c42c7859308da328429a858f0b262d0c2c684af169514ee0048c7b0a7604f46488bcb0b2208d411d858f0b2613d427284fd198232ec5f7821103ca1a4c650853514d2108453546938b1e164c23585b3230114ee0048c7b174a13d46608bcb048208d411d84fd17de08440f28cb1022603ec4dd44298f721eda004c009085233ec628442981ba060c3c0858d0b221e2c1b780f78e4614c2004ccc90bb2106442088a100121a3407b842914721ad2214c0dd1992002434685d9083220f442f80f70236135c09a84cf082a163436d85050aa610a418986ad027614ec12687990b3615b681987048a772d4c2bf8a628853163434685d90832210445088450fba163c7d486b703a61cfc2c041d980ba1eba07bc00901ee10a429a8d1a801303dc66485d908322104450883d1fc2211406e8b790b22160c2c78cbb08263f646208a210d1e1f742ec8405060e21f408c86b70d6a09140dc869305c20b7c2af853b078a059443d887f104620cc3fb91310012434a07bccc90bb2106442088a1108a1f7441e8fe1080a03745bc85910b1e03dc65d84131fb23104134868f09c633042748bef060e21f408c86b5048a076416f856d0aca1ada2b6c58d0b22160c2c7859316ca2d6c0b6913b01b221bc3f940f79992176420c883d10be1a3426c811b17de03dc27c8cc08853330427c8bee81ef037466485d908322104450868d107a217c26984d902362fbc08f8115000e059c4418845100e1f2c0c18b790b061c7403a803f118a0bcc2148161031e074c3ef856d0ad61d0c3a3824d2186318c3de8207179603dc05c471d8bb2106441e885f0d1a136408d8bef1082228442288070e3a231635b874718c627e413d8c0a8e3b2e942ec8419107a217c34684d902362fbc08a80dd09a6059c420888308521c743a182f317de03740c185910b2623142b581d308820584648800b08692316126818d0fc62234225859e8e3b22842ec81830b1a1644357868b8dee14c219cc0690e3904f62c885930ff9037646280dd09f631ea06ec8c506722f2c4648ca109ce13fc27b8cbb17de330408d803908f614d406e84190b4e177426c8c0b10d209fc3ee82f30281037646284e71976232465084f71982) (ReplayFast.packedGroup 6 0xa8e06d80f7103e296419c8c190c2a0a8c2fb8311113200a2151c0db01ee207c52c85d704c628dc584840b067202e43c0878b0c2a168c616846d18d216b451c8a17190218cc15180290a0621fc39186fd0d1a2aa42d783250ffe316415982768b5b0ce42368c6901b603dc40f8a590bae28dc584803304f6200c45084fb0f9221fa236c5d7067200ec13d8805108611b451c84eb11923202236c03b0bae0ce42c78593083211b42d645a381b603dc2eb83391832019c13686150b4600140148a39007e049c04f8025081a31a401d827b100a210c20c8a150b5b320423a8c848b470ce4151831f18d10a8e06d80f7146e2c2440f8a5906720a8c27d868d10fd0a8e20685d7006e09ec40188a10ffe098c51b8b090816306413680b90b5e18bc2f485cf0d362d7206dc3391832019c11f878b05b6036c1b4829884d33f8413485af05c218bc43340db8672306481090af01b62dd460041a58362022a0cfc03d021a022206dc0db006e0c0c2eb82bd1832067c51c82c5185a0ad4048827d0ffe20347f082a30b5a2e9a0cfc03d1832019c4f840db983218540028029034a28e205cc6150be617ec2fc80b901b62b2419c85a30f9600a40cf88c501ee0c1444c48c58c2a17cc2fd85f901b62b2419c85a30052207c582489989fe21fa40fc33916f1168e2fd85f901b62b2405c82f30be630642fb819f213a456c2da887f06260c1c52c85a301ed17de181830f01ee2dc452c45a398320d5c176801723b903de2c8859301ed036e2d1844d01b5168e2fc85fb0b46296440f80b90c2a0c441898b848b4718542fb85f314b617e42fd85a3103f13ec43f45a3817217e418c831b1796067a05cc5f90bf617cc30a80b9063e036c52d8c190b562b242d185f789fa00a22d5c1b1008623122d1c5f90bf62e0c43f831f01b62dcc2fb85f50b4616ac2c1802b103e067c13d87ff100a200c42f87db114222642728b089133046c26b814109b21ad435b81670df61c9444c481f8bf217ec18f80db09ca2c242fd85f901720c7c06d85f314b62f2c5c1887f0b462ec427a881e9797316419790029763079c3a3853a974f0d341ab8c3b02320b7a5bacc19036201044624b738b22164c5ba904d16e52e968b1827a970b1f2c0cf4b7998322dc603391dc96d300dc0a04b0798b2413460a40f79876413460840b98bf617e452c8b07146e02e456480f700562c2408d8b68961316442c98c21209a322207bc0f714d7185450f40f78bf617e452c87810f16185443f87230dfa2aa407b802902b229aa07bc7810f16185439180b90b1a164409a90250a6102e63c0858d0b221e2c30a8b7901ee2de45838b71017213ec06d8a370bf204f46448b09023617ec2fc813d1832019c2c685910a621b1c36784f7103e2e140a181e514722e1e01e808a970b168c2d587d50fb2217c42084d9083215542ad8b3696f32c1c51b85f9027a32245b880b91612046c2fd8a59030605043ed88b316f221fc5c1c4fb063e036a5bcc5a30b5646fa584cb09006e067a5b8c1a714d52c2630a87cb007240ac06d4b078bf617e42f9823f0f160da458380b9161230645b8802b20422e4a5b8c5fb0bf22c2460c823f0f160da42f99021160e02e42fc85fb14b22c2461d811915922da60c485f90bf6168c2d5844d0282036c3ed84fb11662d768df887e961317cc52d4b078bf617e4582c5f314d6069c5648a5b089e3212564c5910b262e4c8268b8294d713fc30a87810b1a16443c580f694d30c4452c8a5b07e6316252dc5910b2610ca52cc5910b26312c8268c12947316442c98bb094531d842c0419f8b22164c0cf4a27813e0ab2510c63b024520c64188bb6943f13fc01441a5834a043481749f1821a26ee0d88084915b1cfc32844738b1e164c0508472909b093c456480f808e45f23e5c005065240a45d747c98d1a46fa3e2c68d0d69001646480048d5f1f2440282788d2716342c984b3098e2c12345c12702c102f62fd80570511001600284f90179118e31d82ae8653012c80b431f889a10fc2248c85027a2e620cfc5fb0bf2063e5fa904d180102f60028009017a13d421f8bdc817b2f7c05e8bdd023f17a42c88593233e10d205ec0bd001100160028028817b2f7c09e844d16fd02e62c885930bf617e45e8904d17bd00a60048be508862f7c09e844f16fd001627e884d017a00242748029080a175401a8487000a02e464d8ca50d1a106441e811f0b5e098c1348c03065230f208fc5910b2617ec2fc8c1b209a320205cc487006a00242ea8093023e113405c411f890e00d45d3819f083102e600485d509d22e7409e8419191220f47c68463092632a2002c84d017a00a400484e9000a11345ce813d087e3222002c84d017a00a40048005017211345ca40b9817a00144268029001204f421f8c80800b213405e8029090e00d400485d5083220f442f88090b5a16a405687810b1a164411a823b0f1618cc29a869309b2001408a80b9186a310c2268bab007e069c2988723063e26ec0b08c27042a0a2c1ce834d05d102e62d680bd109a00a424380350012175420c883d10be14d426c84d302d204547c6809308c21a4c31988411106228442287cb0c5e047c0c7868b0d5e1ad43a383110f8a11345c38b8b170a02e41ce800d055d1f163e280088d171bf434587c5835211345c447438b1a1644298418f8126)))) (q (q (ReplayFast.packedGroup 6 0xe7c1774cbb801a00540454cb18f323296126859e9943002c8c74c9b83f6030a615c045185532460068fbe98f7110474446758f2e19d206cc0d9115d318e1d182ae98b3417c2cf4c518842143a620c12705d930f653a8a8506ea27ea106c20d019130d607c8160917f424445f4c2d8e524002615c207238a05822b6c56d0b3d309e0349204984b40cc2cf46758dba19d43828c219176229260fc09f018d306e129820e983301a421b4c178d1e04641704535823214d260ac0150559304e34a91d29823092c83e4c0b8ba646fa275c03909d512d618291d4892b12d424a4c03896e43c251dc24b14752bce26390c491ab180457948c588962312461c8d5118522de09788b690cf09244334129806e04a25fbc03509d52fd601891f293ef00d44fb4bef87e246625f3c4b1210d0a16135828490e71bcc4394be1878a45125e9c24921a92f460208f82979704d43e54bbb81ce3f0a5d8c7a320212e9e2c78f7681ef03dc6124b858886112473e4b8380d240525bcc03b04f52dd62f0871720712dce30086030f1d2dc62f1918096bb1b741a94b4f8ae2433a5a1c1c50a992c262df85b70c452c1e583844f08863542583cf43088a35aa582c071086927b611b8231042127964f289ed096613245af49ed93ca278c25889ec95e718d42ef85ce93cb131c26284af13c92776036824293b73d9c4ed89dd09662d124edc4c7095e276a4efcaf3098e131425c89de95e72bcc4f684bb13b92bce26484bd169d29ae5798b0511aa111c5354b0595e6230c6a384431a912bce58288d515e629aa582c8c31a892bce46a844f1e412b2674c84451d1929ae4628f2e91ab112c46a4a69887e11247444a5b94b610fc21e8f5894b73d1c2248f4094b32964181831b1dcd296672183051c0928e651c8305060638e251cce0306363b8250bca171dd20c6c7044a17860a0c0c72548d5889a110479f48c5889e111479148c39186359421f8d4e9187112421e8d54916f08ec44cc69f05dd21fe2c980e7048521ce273912c90cf15642cd481f8cce173a3e4c0a90a8611c2349c09f055d17e612c88d5228e163c88545f184aa10022e6c24903dd16b612481f08b571e6409845358d1e0b7a239c799049a43bc89d435586360c1c5fb432186420bb219cc69b0dad0a8e01b8fa104f50a1e103808e833f17bc19e8280831f179c31d85aa82530c3c13d41238f3244ca08fc2c5055103de02980f7023e308427a8c2300a6307c09188c91835048e2c78593092614d423b8b42823f014c27280f7887e305a06dc263116e3f9c46140858bde0a1a029c0850ba621fc2ea84fb00a502160428ac90c2a047c09187cb005616442c981290be2013c0c7887f09ea139458480f7031229640cf904d1846045406d832f1ef5067e6468bcb022b0c645d840f78252047c091900302521394584840d031e21fc1518615023e048c3e58115010a2b2401582f302821f543ed8fe110be22cc26b86b50dfa296418e80f705be05b41aa418f89f604a60298085089a2b22091c5910b26063a08fc615024600a408f84e91611047e30a8123000a28e40148085159200b42eb82630172102c094887f0d1a047c60c819f0b5e1ffc13d8317067216f4534419f8c5e11cc2d68c80823f0214564844d023e014a094c12314d5014e2c8859300a5048e08a8085159200b42eb85910b26048c13d87ff100a200c7f0885f0fb622847cf9173028604a452c8185209a067c07b8355161211342728c6886ab1a5416f84d706aa1b84439419f8b2616448268085159228dc1ab8b090b9a113463484fb10fe0a8c35b84d90abe13d464641158236046408a8b090d4a03da094cc19081e0214564802d0bae09ec40188a10b1a16447cf917314b2060c29886f70e3221fc15186b482470bcc18d8315061e0c0c43f8a5901ee1a6c38c8ffb01b716442c98b06810b04f4642813d1832019c042819f147102162fc8615000a04f40948c19010a31640918c0100ce036c2de85bb047e1e2c7fd87c90d260ad461682c511a60a4c1ce838906d11f2618783f314b11a4e2c6859315e612bc57a45f9827a04a460c808518b2048c600806701b616ec2d8823f0f160ccc193836905260b1461682b50b560b5434989bc82470cf48ad4085827a036c2d880851472048c1438c008247036c2de86150bae17e2042c13d1832019c09480db0b7a16ec2d88615007a3f1c0868c01010a175c0c18c19143e048c01b8115062a30b41598ffe8bf3001408a85f7806e479208ac5910b1e045408d84e1161116ae3af864c88db081c85a412981b616fc43f82a3027a04a2151c5910b1e1a343478b091fb203da094c2a31802098c60c887f0ba6036c2de85bb0172185423685ab000a00a451c812908e62c24640840b0b5e16b63198123185916ae1518c0110fe174c01b831b0b56296437e916a8b573064033887f054630042368fe106362e9c14985d301b616ec05c82c5185a16b42d58c688b5b098c2c78593080a16bc319846b190111b62e987ff08da168e01b8bba88db22bc3ff8c190ba6036c2de861500520ce413d803b18d216ac8df8a5886730c1418880f714b20d5c7b742a381b616c4143c0411ef9036e30a83391832019c06d80f7146e207c5848a59054630043e58041050e21fc18986fd08da40ac634446d8d1a046c2ea80390d6a22cc04587db1f61) (q (ReplayFast.packedGroup 6 0x1d8c27c834905b60fa41e8855303620dbc32b913d230e14841c08ea518413da621e84491e1d12a67b484b909522d7a902c6090932306279dc06723e520fe2b48881107d371e23d8dc69cab0ad475c4d979caa0acc15c8d9689233da424840db856a036a583cb071ea23cec2238d6087a31a0c1e84f7184be3f6a2cbc79b1ee2165a900c60b052941c63cd90710cf5124656b849115c947fe12c8112a19344b47c34c21a1923084124824d13dd3086196859915d62ad46108a0c99ab335421f8cdca3fb11342208f46a3f314842194e559caa0adc6c04ccf8566333a8fbd04f23c547d612e83e5203133e615b8cf887a30f4431a82d104ba3f6c896864e82df05bc81e51f38c163f4a8f3c60b059a3f4a511c3e51445479634686b6a3bb158c2d6c2490b594766300912f8bbe189a82ec6671f9a44f282acef11a66113477f43d185a20f42752d05521910f4608786830c6a193c2d885df0bd217441f486d32052041c39f82f30f0a1dfc32b905d225a35bc1f290191d4a032c3b1919b06de0e04013912f0726474c86483d120ab12e42628ace87a33a3c1e890551a2d43265598ae715ca432456651d59c5a112c67a50d5a0aa344c68e84491a2d415682a844f21a90f4613d8803106e0acc1e851d3a3a6350469c84491a79474e8e9844f089a3c1a8e9cf0b08963c5a358c68d0d610f7e1ef83b4a39f421c22484431ddd41e63cd824d20f144be2b986670cd63f346b784a101963324007912e9f3f175c35743e987d21e143bf8f9ea38b165c8d5d06f0cf137162208dc4a1ab112c7614c21a356223233bcc210ced1b2636487228d5f0ad4357501ba076435480d51bf846208f408947f18db6142a3a7c7f10e9d46f62f38338984b15842ce4b5d8f3230942d5439996ba08841cc508b849e02cc2b1908aa373018414551b582ba085a7d7c7911f5d434609a818c9ee73dcc86851b38af21d8a8d5c8231f09468618a8e42a3371e143bf857914451d2645887488adb1e6436d856ca33331ec1888f311e8211046b350ef85c643bc1d9442b80c210aa8c7c03d010d45f6008801f018945ee21f8a388cff159433f50d3881e434a8b9cee705fa3a6a8b8ce751da60c1478c516d8f0a1dfc2b98a2286a305941a85159a36a15428a2c69b05d9434e20890d3227b039c25051338c1210ca896c5b1225944be0e8887ea25b16cc33850d38b7e434a895c09d0136090a885c12f073e0ba2882c06d086d3cfe36d84211e7e143a31fc63f055943c60538242829305bc0a48024a1df08dc1b450bd801600540654f739ee641ca616c585185a219a590c5610aae2c82809c55903723e920f6c56303d923fe2ba88fe90b312bc210859f10b242f27dcd0af20253e2e06f84af1f71296e52d8f8a829305240d950e18b7a170c3384f9f8da63e7a86ec36906ce05ec7e950d583960ab26a4c795027615946a4476f8f2209243b750d38b8a19c2864c4bb0ce943160228160a18718d4326505d8c7e289a3b7c3cb0edd3526122859b111a222c3f187ed1a9206323b7c5650d5a1dbc2cd4fa18c02188a7c3c6350c9d207e335881e92d3092c7d0418ba0ba062a47fc4dd16851d9e3b38f868d4b09c420986a50b9d23f647e88ff0b9d259e4b389690b9d429e0fe80ca91733a342208e848ecf1b6c43588b90e091c1e30d8a828e071c1c3b38702a14b22242cc50a3838a08423b7c88d111622ec45887010ede40222d6c5ad0b31427605b9132a12b028c156509181be3ee60b68fb88fe31fc40f7508fa27a06dc41787f48cff19fc83941f3816e07ca7dcc4210dc23ee2843ceff1dea10fc778507f82360a8a52dca5b1e6e110c792462d8f221584126874d0ede18b283ec577214d3e8603e8fa0a0f746ac380505f8f32167a079c01d002e03ca82acecd089a3b0281cc17f06d9173609d83cb17a61594446888b0fc61fb40c582210b993f560598dcc9ef73f547bd502f82da14327ecc76111a13a963bf8789071a1c8a558c16502ce2ac2693c3890e4533ee3cc8aea942f285c6938fd91d49296652c8e9b1bd20c1c73345ad9faa16b20fac1f519f5404672584491c5d40066e786fd1ba119d630d86749fff335c6e7844d1b713ff609d818c9fcf01a42504fd9860e0c6c7344fc3887a3a126f3c4c51bcd3efe1ed83e505dd3ee686484969f6f1d9c6284fb194d23a627d0c1671f0e3edc0c84f9f8afe1d8a7ccc1350a093e2e52d8f3094d329a47404f8782ce3dda232c2e308c93e160b28b5c9ef709241e0908e9e8704ec7a14f7788421b6c2874f678f36167a2cbc79b0b2d349e50b8dec947328e46934f43848a41fc0c64de78c36379a79fc225092d3c8e22684471cf93a3e6828e81089a3a620f9c13b03e5399601d84189c0703e40c04de78f3642526b7c0e7013a028443f8cc90941357e26d8530885717fc2154d5583223e643804d5382fe0daa6a8c4c70f32093c2cf865501f9353e7608ec50882345a660c12f19811abe01986af234135360dc9105208112462558ace84371c8431541f584e6124467b83031a5507ce0f9821b03e9352611081ee9a8b14c4271851c9a8718ac1c7808c9a6f0c1c6ee4d279d1e379c1838e649937027464d4d1b80ca1472686c7990ad9340e0398fd299f712446864c7b9a0a31ec7404ced9aae35c421f8d4a99c7073c0e283ea999301c428b84389983) (ReplayFast.packedGroup 6 0x2f22254c51f0951212e2258ba289532ea40bc86390952150420885830b0a13e42ba8573188e212c5c88bad132a324c6514bad8b06120c5d686850a2a324c5dd917c9723212c31c84a9099a05e45d485230a4215cc5ed885d0f72210462385751f5a120c21e844b20d62eec5dc91911721212e2668bdb10ba1ee4420857509f22ea40d286390952160c5f68fad090610f42258bc9191e2e8c28b884a988f05e43254bdb8a42148c5d484a90a8214fc0d2817919722f6c64386231f4218146234c87997a2f6e28a843d190d2ea60bc81a50c7212a42a084110b0611bc7e88ba9003e120c5e48c930d0a15cc32544a98a8218e420881a502f2162c2c185850a3e13d463c8bdb133a2ea46498685095132f62c18ca38cc61eac3c74bdb8a82147c27a81a518f215cc31c841102f2160c2c28bdb132a192c3428c938c061bac2e74bdb8ae618e40bc84bd0c96150428f84f5034a31e429085230c7210440bc866317b61df48358c479ca235125edc6630b0616145b9878f0dd614542e78bbb11e12ea62c585850a3e2d125cdc51f16b52e1e2c385850a3e12ec5a54b7b808e030a45ac6390b9d2216341878e88cf0b5c06340998b16161c04c863308cd21a633184a28d53193c32986630f3e1cbc3c786eb23d10696224844302f2113c5bd8c67171a01a426685d3034a31c427184e9231231d45ed8869188e1aa40948ccb17f91aa618986fd0ba6200c40088a10f662e6c35486b890d305e426685870b0a06c45e68bfd006e0c6c4498807110a227c45a88690d5215a42428b8717691aa62f985bb0ba61cfc354864b0ce61872434c5d30d6e1cfc51741a580d21a3442e885f115e21a45c18bdb173606946234b9b8626302a434c85d10d2201c01f804117b62ea45fe4b7b883a3e748c08b7b00b62e6a0bcc5e902f12e6e2728b9a975300dc5d44c7d8ec20834627c2d70ca13036022908c97e3028434ac045018d174605080c689a70c6c90444618b16161c230417982f213320c9c2bd05b105e62dc85b70b6617442d885870b0616242ef81790896112421e8ba3191e30646648069230e144465c868d09a61ee44208a3517e2039c60684191f5a009c01a8bed1792064c34a4c0d8906120423a8bc9197e327c08585431f9928d62c4868d0b0e134c43487dd0306069c0d88bed189e00e451a4bf1a31e021c5e48027090610620bcc5df18f2110c633844f171a05e42d891870a2231c42918bb500d22f345fe80330d1a161c2c484d310d2201c5d48b8317b52f36020808a97530c6c44941798b62461c2918c1900d216e42db8ba9231e039c05f825302f12ea62d88cc90b06043401e80c5232206b4895410b821621fa425c03d1f9a126c05085431096090a42ec68d0b0e16242694193813a44ac0c9810b231d1a56012810b01f11336266885d18fa112434a44cd899a217463e44cd899a160c2258449087a120c24084751752331c6498bcd1986328c3028c270932461c31c91930a2a15043c786850eb2192a42ec5e9099a3e7427a8bcd090a330a04dc09b01423e4234ac5df198d11860498460899b1a545f884cd18fa00e42258449087a2ea46638c930c0a01a48c38511197a13543dc8841083217442ee8c0d008218a4293808a899b1a545f8922b1752113c2228cc719261814913800b009210e45e6851101f632f426a85e30b161614430885d099a19cc2908622a457010c913522983ca15aa26ac5870b12046c26a52278bd21072912c27f02ba032a34ac695244e48945d4508d840e4232913c43d1706324a912c44b0d2b13f463e42df8d2a0b7a87bcf6721ee143a911c79b0b393fe63318ff922454786020806701113c8e374878e9d8702ac8f0461180e6184275fc6e70e4538063d486630b4208cc2524de59bca0c6c1828e009cc73afc76184471a2522e67318f23117148864e0807d13fd184630884369cc7342c67f843f1a012d461d28b509bcb37941838e62a43f16ec2d98628a2cf1a7c17546a18bb6459a34ec6a10d3948761978f7ea437181c14c52198d321a5c3c75217848e0f3405881f0a26b1b9437185cea197107c89346938c761a4a831c7a7071a34da728c23d094934de1f185f09a13092c83146c98f460e3436446ff8f2e132c684888d111e22ec45391350dfd342612784cb0b3d22fe69b8e508d3b1a743c7433d867a3422455c4332266054e306878e828f2dcc31140ed82a6051c07682430382432a452c61b154d01b6036843490b7186c32d88bf22a119f632c87970c3619f445288ab10de216a8e7c17303653cfe8e78e4090b7216c79f521582aa084a8d8c5b12361484e044806300d21292908c0690111483e12383cd01623532310c6370c99187e1f1838b0be10336310861f019905162ee813f823645d2001c145000604fa906c6870435482e3028626a32f465c13a51cf9c5210fc7185087a10e473c779843d1df101fe015807e87bf1cc41ef4f8586ea3e12904c02d112523fe39988fea0fb1cbc83e4d538de6354a681c6111a05346e0348d1aa3b31a048ec519b8ec21d741a5516d8f32166a0c5c24d031544b66d28eb3056a39ba1e8c3d123e93af6007801701150f4634183d09d4b004400c808a87d339e46d882b51d790f4636983d119960fa41f2919a984312ec57243e987a20f9416881b1197618d432785b1225a45b423887850efe))) (q (q (ReplayFast.packedGroup 6 0x164c656831f087a112c0048c8d184e2e82170c50317d5047e27d811f18620ad45e38269995a15c42c88593087a112c64687fd1741047e6628a15193a17b4311811f178e024c31d831b006e13342a285db04c61b0c50a8c9d08123f843d7826911a6308c0308057106509a61c9839d05c230fa08fccc50c460c6c26685ed142a327420485450bb6027c3658c3f0e6e3f8413482e10be610cc1c9811f18451cde18d80370bb61b0a365c09f063600dc50a8c9d081215142ed8263073a0abc154862f0b760b1461184330b5e1b0e3ff827a886716442c985ff08663232354cbf720b24792311c5ed0c76188c00485df0d0e193a342c5db174a4792311cbeb0c2a00145e3809f008a081c06545ed8f0e1e04630876305722f1c31d855100120c7c2b8c91f18ed15462ef86870c99133608d811909991516347868d099b30fc51b8cb6873312fc91142dd86e60b7439387910d5a0e64463874a87332084416839884af071412b85710425127606a87f889331b2c35e85ce885b19b43c741a584924262085c5890b0e162c0d2810b17362d52114c6050865042e08582290a3e06942c5858913c22d02114c56f021507360e685508217126435485890b0a162c0d28b5702161a9c3ba821f04521dac308842d0a2a148c2908a2d16c2127442580751aaa0dbc1ba8d53167112762c585870b0a2d6c4cf899d0b06181424186850c4512662c281a50b1616245ab85230b0a06942c5858916ae042c3538775043e08a43b58a2d09322d8427d8873115e23c459c44998b0a06942c585890a422d5a216c4fb0215069608581a5093a1dfc3bd84e7085a11a424c449d834a1eb45e644998eae1eac5a2442d893e13347c841a593ce28744fb810b0b0e160c2c281a5135612742a2842d0932486439945458b0e16144fb81a5143a042c3538775043e08a43b588731676151436186bd0a462cc45b78a3106e613ec4578d548a8b27dc0d285870b0a17b44d589ad103e151425245ed821617b42f08868893b27dc0d2849d0b0e161450e810b0b061cdc34b878f0cc62e1c5b6473793ee069435485850b0e26ac4d6881f0b0a06944fb85871f22151607389eb097a2d2a24ec9f70b0a161c0d289ab135a287408587850d32127c21685e70e6d069650e849d09b6069224eca1d13ee22d411c849d221e151245ac469143a042c45a8b490d321cbc5a98b638b72194a5a9c73302152d2650e858309b6153411b8bad0f1e14542524b478e5e08e4273854c968b179c3254a35871217c250eca3513ef23444f3c4f7021526ce0e7873b076526561c7825b080122be225844518cd212e4ca884b18f11516073823d0b061e3c2a2840f085a042c2c288af0bce120a2a2c51d0a8a127a4cac449089e2e32261c9c909862b92478c3751aa922d6335842d094921a64fb84490886319a399c4110bce22d2354c5e7021515460e48024899b08e424d8550895318e423841a58a92152c3c2910682f3073c85d410b899a042c2c585890b0a1ccc434817916ae2d8c26d857323e105e62668a350a4614840bc810b099a21a439985851abe06947c8849f0472103c2a584a90ae626ca0d2c869099a357c399810b034a05e42c185850efe1e143318549028e13d42b986a916a521a62668bcc8e6713342c3858515ba13342c5858515aa05e408584cd0e6616144348f91093e039c20784a9115f23c425e899490d305e439f866321851cde31b85ce8e6716242c284cd0216162c5ab87331f22039c4f484bd16911cce2c485850b162d5c3318b6b09762d22354cc9f08ea31e2266c51f021623442b785870b122d1c2c485870b162d5425d84bd16ce21a44f344a9893e3e44288842d04721544241c7330e6e173a217c6631f21042e50e851f095206942c2810b197e10bc63c8481159910be08581a502f210bc7ce8bc8885f162c2c284a9034a042c65f8485168a161c5a58469132a287420881790b061aa2085c585159a28742548179099a160c0858481090a10bc8bf863923262d94638885d10be22bc0508505008a48945fe8483181a3152241c5db0e8e0c5c8f2442f8822160c2178bb48217287420881790b06042c217c41d001a004431c91e30d5211c2085c4a9143a05e42c18c7509062f1431c91931fa2148c290843d0896322c5cf85150a2e10bc216918f0c46042c2a3868496cb144c2a286850c9d2d6685e81dc943b287451ac5890b0a2b6250ec4a911a127862c485850b162d5c25d84bd16b2454c4f049f7991e10f463c49a58bb227da29fc0e7094912a6254858b0b0e162429f89a50ade2d1c5aa84bb097a2d9c5dd89e6934b162c2c4858516922d5c25d84bd16d62eec4f4453f8952161c2c485850a7e2d242b78b468a7f12a420881a502f2162c2c185890b0a2d9429f85410a862e442b78b57134a126c24c84bd13d2287465c8a3509762daa51ac5890b0a26940bc8583146a44d48ef4a35834a133429884f518f228d45d14a1d8c0a332412182590a6244d450e4ba388961a1c5d14b918b7611a42194b658952161c2c484bd13ce18e42c485870b162d542c28b65034a05e47e684711ee200748c09187170616f430284e1172231e2254c4a90a3e2f362c3858515b92ee67d086230c0a12925d6c789093214725d4c06917992e6e2c585870b0a2e6a5c8c1a5099a32e45f6885d0f7221047d684831f9a) (ReplayFast.packedGroup 6 0x12ae5e484ab130a259e2bc88d08957103c2088b6b095623a2460c1f31792230448187e712ce15f44c289f511d22dae260897c93eb15f44c2840f082212ae89e897f095625f24b3cbc9118215fc46f857d1309237e0b3840d08261e641268b5d18b21a9c7cc48c18afe103420986d316d5216e26084ab11ba2e9448447e786de2e420f9c1f311f51f8605888fc88cf0f1c84e41f3979207cc2bf83e70fc2085c010801308cd1f8601080130fc2119e2338b9a8fc32f2417981f30afe13fc5b787a307ce1d8c39885c900460bbc3c18b911eda41244fa47038f2e216a0f9c16706ee0bcc36d8bc90046004c0b08c4712d207cc12288df124507ce36d837702ce0bcc009802302c225a42068413031a1f7c3f087e710d61fb4460914f03e6141435387030c2a103420784431e7d07ce2e485b70b8a16fc2a9857912ce248c4cb83c703e525a620684130f32093483d818d0d4e1f8c282888d0aa645b246fc5b70b8a237c841864e91bf17142db88df12d224745cf864e988f04ec4884c3f848a092c46f4c339bba37cc1828dfa98630f645ed4c23811629aa60ac40f0cb619744c38bbb12fd212e4258934981b16dc2df862890b3197442c49a3881e104479c44ad973e12b2438c5890b0e268a06bc4b300fa035c12581671eee425c4384bf181ae03545f849a9881e104c0b381651351302611783b48e93166c3a4888a92032dbc4804bfd881a103c0868a6a894f039c253497787e22dbc4bb4bf78cb2196c5f8c99f16ce25da4ccc91b0afe26622a8c5c50aa12fbe1f88bed96de25b25f5c23b0f1d2de62ee8b7890331764347881905bd0d9e374836697c33e3441e8bf697b7070c1d741d9812e07621bcc3ef06f12f36131803301264362519c5dd14652f1606b8bc512fe2d9c4b64bc98b6e17143294bc78f2a404a5e2c0d501be23a45d2897e976b251421089408bff17fc8dc4bad888236fa4d4c99123ae26a246bc959125a235c4a8496f87de0fc44b74ba5881e104489e4b778ae62dda5d1c24f02012e8612784cb20e12e7e207841116c1212e1bb89549067212c4194b9b8b6e1714327435f86be0a624afc411082606e40db896502f2257a4d3c40f082605940b3898f23ae269a4dac22f080126c65cd89b10f3626d25cdc7970f3226ba5c8c25507ce40625c6c0b1223927861e289e0970f33446678ccc96ef104420991f0895b1304256899e96df16dc2e282d30c9d07c605981f096d705742824b678cde103c20880f1094d2d9611b823104252d8e20784110cc6129a5b0c663093d2d6e0788f928d531764354417b87121ba41b48367047e05ec8f3878e96af1ba41b3905321b907be0db82490f32219c4468889111622ec41687ed1f8a07bc17c8307026105360df814d04252d5612a8c3296a712fc8384b4b84a244a25a4c25121452d067808e9b06123c6259ec5e70c9d2cee59d831710652cee59d8def0602377a59dc2ff063239aa59cc7590ea61e3a51ac60d0de6461a518c387206906960db8563078202dc0d24a2d8aaa2a8a50ec60d0dce461a4fbc4af166912d66f284b493cf18d431b878e93c31e542b28f72935716cc8d143f796a20fdc3c7499d8d761b142e7499595d60ddc55349078dce1bcc1c849058c1a1b9c21d41d79bda0bfc734411783ae045c0a148f188b602dc24648c797de205a45ac24f20bd22be4de807d13f521e63799038896b12d4743487384b6473a322c5e51fbd1506320854108e102ae0558645055921a605787ae90970c1418b831b1bfd20ce4198303062a3b5a419ce2505fa382a0f8c1b7078a07c2412c55f1a9920863d389948feb164487147c787020a623dbc69f05e11ed6346811b22f1128e1cf82f0843b176c8fd410584be0284251866b1add03fe07f821d020914f62ce88790a791ec6260908a8eeb46c47e7462385520aac00e86228e970a5414985bb18291cde0568c02877f132c8d58fdc85bb0efc16e46cb8f4e28d2361c1c520fa15dc1098bf10429189615480a321e1188e2dd85c305de43722f6c57b11a1160e483890500490b7e09082de8ae3175c13b45459e163c1c2218f028a07380c12144cd8b8e2d8a25ac2731bca3b7c1818e2e886716ec2d98624884f17042dc862485cb1ba41b442e185ca0d92144d0ed041d09a63d8828883ab1c5c849411f8cba424205dc04b1f050186665811280bb10cc02e8c7680bf099c04887ae80bb01748158c0880bb09a4170850318ee01742ed84fb198901765e380bb1742140c63b813d191a017c27d805d1989017e27e8bea80bb151408f803304f2200c45088050fb61ffc42f880d0126101c1318b770b1a160c2c984cd06361eec2fb917502861adc350806100be0174630824503aa1ef43fa822d111220bc4128faf226212d461f8be1146e401465b8c3109ae0e742138b3c8a072f1c019811f0bba09e4402884317ee0b8205dc0bb05c3232464e40bb817633142ed82e1178d13be343862685c3024c20482e10066047c13182790a061ffc63b87af099a2fac00285e31f8102ee05d82e18b22164c02b80590f6d02ee5e380bb1192327423c8cac81772f1c1708c9d142a30c4048850318ee13bc65b840b01750b865e384090126140c63b80bb8176133417040bb8066047c13187b50f8e02ec07d8cac823f047c2198c768a0716442c9844d088200241148c8c8867)) (q (ReplayFast.packedGroup 6 0xe3c255441180420594684824b0fca05f40818fbb019e2d8c4a042d585aa24b42078bbb1282031400d840d002614bc0458a6b0e421042297c40f1776250432e80c50a4e14bc4a28f8b12991546062852d0aa116fe32e8f8a8aa315442e289510826103c5dd85be8b8b154406287210046103420788c512a22eec16a8941127224b408f8521128916fe0628521176915462a888fa804703141c480228aa301f447144ab8042103420781399a5a04e46974413804210342078eef08963bd2208c021081e10446978d31092634ca201cd2f087e34d2158c441089a3be209cc43d1a65008e06287a716de0ac4374840f0826475c2e480230b7e104482490dd06d608c420083b91f7e254416b85510e460c9c47d894512b20bbc49a858902f2129c4a4813912210ac629680c48043031429688fb0d52100c1b780c50b92008c2df802105de12ac3748b6f21b900861588673129a09342628f67111e229c010836f16de47d446b42b180420b5c4a84087881e104425884c5227a267a010c021080617145b782b10036004c0c18087081a103c49e88e3125a24a403e829f1a2a344c21e8d4e8d5314a406245b785f620622cdc829100114e63c28762895b1134763440386de03145b787a7095a100412e85390806238c06a892c8a7303143d38401046241241b5440386de2dbc20180c50f4e129c2568413082205e47f6891112de14e40b2894d082610440bc8959178e252229cc539131d0dae374836a8a7303144c8898d178e14840b3898a895b0dbc06287a7094e2444209841102f2103c5b7836f080603143d384a707ae12ac8eb887107720914256813b0a7225240dc8139135225e44b588f507e2035405887bd0fd607aa09cc245018a06e42af8a6f0fd61fb44458583027214a44d34139818a14a409c45838f2a166a29cc2d712b225244a8855f0e4a06e43c9874e895b0914209841102f2103c8eb8871018a1ba41eb84030f4e2dbc2df8989130625b45f7895d1302157c0dc8167095a23a416b904921ba0dac1d0823f21a63c8a256c0d5119e485a255c93906e224d2253c3d90be1100e06287a716de00842e2873107b6100411782ad07690ef612d83870f460f6c200439b8a1a088483241ef8f061d8a091cda908f636aa06cc4c1049e22d405a90f4818b255406280d90a46251206cc5b70b7e18a400d840d0026103c61140d7849a3162062cbc916ee103c20880d70a56036406289ad11e6048c0f78b9f132e3ce44cf41ef9792035c29580c5135e2fdc4d880d911e6048c4bb8b77135a1b6c2c4841108262c2430d8f4d1ea214e47c741238a56048c26489ae824712b44cb40c581b2031426384b911dd03163cc839b227e223c0be80c501b2035c5e48b770042004c063812303de100c1de815507ce085a201c24f0162435c5b7897312da119c4ba43bd8f320e6c89f888f02fa093c06284031235048e3cc839b227e223c0be824f018a035c5e48b770e7e15fc5d883bd02462664201c0b516de435c48a4123849e02c41e390d716de048c4ba43bd849e25f405a90d717d90e6e06c88e2818b036406288e683e70dbc2d540c58f3203645e480d716ee1cfc0108013049e44fc447817d03e615fc27b84f9018a0e6c4b289611226268c059896316c6033c080439b881a103c2088413161229ac52d8f3f0362421c80086fd06263d3479786a91ea107ce3cc80d91792035c5bb85b700421714009896512c2193c4d1855512c62d9c5b1895b019e08e41f880c7081e104c84f89130166257c7d28dd30a12370a0f7c40d08261b4c0ac850481b3036406b852b1299036606b8bc917621e6406b82590db62f245bb8b6f181a100c06c83bd03de260c48b897b12da305461641ef81b21e6436d858903de24844898919122a06f439483bb053e0e6c41787790cae19740f9891c877b05542bf83e717fa085a0f7c7990492129c0f7897510b22e944cd41ef877a15640f744a7849225c442c8ba51325100e2e480230b8a0f6c80d9019070e0bb20f9c40f0822129a06bcbc916ee008c00d80210026103c20881f31182035c481890b11ee12ac48685590806222c42986b707a21c0c2c187df094e24223efc5c90b6e17142df88f111f91c0e011801b0042004c42d85828d6f23dc011801b0042004c46e87030d6e13042c147038b9216dc2e285bf0fc11ade46e8b77121623dc201888f02fa092486b89008957035c46088f717922ddc48580230036008400985790b06157487e88dd018a12f47ea44738f424212201c79910cd035e5e480d716ee252209cc92312ee23cc0dc8bf10f79035e09c80d711822f2423987df080630fc36981670b12141c5bb802300360084206841316de1e8c1f2894d0b1a15e41308fed0a0a1d8c1c0873112de074449e8503037a43e2239c1391792035c3698167118210342098403187e0f944a685791fda14141b790d0880716dc2e283ed85ae193a09cc5950a0e14c206cc3ed07e225c206bc167118207cc5e48b770046004c5f78161122e03644c188e90956035c4c28799178a404a06cc1f31182004c0118161122e1b6c0b382450956035c4c284730f32236c5f78bc90e7e100c5d2897f109625a446f8b5d0ada04e409b85730d1a174c4c186b701b2404a06bcbc9081a104c3d085790a0a1a9c06b908511d1035e06b897f16ce2e7c4b68703130d) (ReplayFast.packedGroup 6 0x25c62ac84f900b925be2ac84f700b914062808bce92db25b46078313179d25b6187831117e525ae2ac850100b925a61a3834b07ae0bc24b2c02d0d0925067d6883d1fc2046434785350bb23eb44a0884106ea45a2017c965007200bc5bf496597ba00ac5c749638b1a16440c1853092b7256c63282fd188525863228bca92b32e4c4ac8c6f08822e624afc5571499257601986a092b70c1418b8c3692b310f42228b8e92af06c42c685910e4214c2114c5910b2608a24a8c61b14a510662ea8039083125067d680391435243e5bc85dd218239922acc90f1282163c4878acb121e25442ac8a4692a3243c2c78951129125560ae8b5492a3154c3c38781046a08ec1f3876309fe084a4a6c03d239202224a4cad30aae2b2a4a2c0150111250e2ac8aca92831634566493d927a299c2ab8a60927b15642b28b4c926f030c593435586aa2fcc5e7830517a90d561aa8c430606303a492c5c30b6a193a487c8c9124a11dc23d8c6f1192249423f8477121d24964928c6b09023262492cc99123e12145de40598bd2193a029c05700b2014a487c91f178123e600591c891c31a343478c73146e30e2442c55507311fae3ca8af28e9f1b8481744ab870212ac87783690ef61faa366c68911091afe36686bf0b9d172e07580ef11f50e0e18981890f6908b60e7873b0e1e0ecc055821902f1030e5908b230ab62cc2011c0b12235007e3a78957045a008c49881bd0b96008c4988383126e249447081bd0aa209c400f826d04de00440e980b101860f5c1c5893b053e36446c6834f1b251d3e011893107ca06f2116c8f9004624c40de822d0b970f8c487422d91c2092c11689250aa20354011893107e206f400f801103a602c4061886707ae423c49d402380460dbc138826d0b960ddc1b8895306ce24da2e5c02306de23e435b83730a5a254a0c9c43914d5008e49e8193004606f42a887ab07e6129c492874f0b9524f600f80110186008c0de827104d62384492890f01620fcc49ccd7d1b4e0c146d04923863637f235bc27104da1ada2e5c27104d609bc7568e53060a3ad2011c1930b9606f41dc855104e209ac13787ab11c203541f9892512460a7c49d802307b6129c4a38957121e06e42af8247016241a22e5c5cb11c214a4263894a8b970bcc0de85cb1ff507c6123856703e124d63f69216925b01c44ee492b8abe483a494c7a31445248e7578e5705ee0fcc759492184a2409c107491d9cf60c1c730491b84aa1e8c1f381c5174e15dc822491981de009248bc575038a206248acd031f2a1842489c5db0622302c8b18276912f046c26c45838e4a155c44b88890b0524463c4877f0e45098e1319196921b15845a941538c12054a485c3c92011004e009899c8933004c24c44838026120a0e6c01303990a260098288819b004c0664909802644d2076c01301d905be009816e8293004c0a4481f8026207a2fcc0130bf1235600988d49207004c8a349018026452247ec013229523ee009911891ef004c88148f580264142479c013206d232e00988ca91e3004c7bc4025802600922e7c0130b9d23be2ba8b4891db2b24685438384e209b41c1903491d70fcc0de467f849219fa474c3b9167505ee3d3817a91cf175c8db44a3825e128a10ec033043921ce1c3887291cb175c09442e182ee0b82471c09f16a1237e0858be291bb042c63648db82162e5a46bc10b195d233e0858caa918b042c60e48c182163132438c10b185d21ae0858c0490cf042c5df485b8216325a42cc10b194d205e0858cb28fe7042c641467f8f2a19fa2e6c2490b991aa682e853e8c3f0f2c6a445b9970a29a2266c4c7182106f62dc84cd0afa252c0de83ed11c106f62a8885b124a0a7c13781bd1d72130449f41bd87da06f21ddc0e71f2108b6138826d02ca059c49b8879128506f647084cd0b722e441b781930f3e0954361885b0aa20fc413580d5124a251c14f83bb0b0e06f4498861f09661aa447c893712a6092c0b2822d0fe6205c16087690319171e6588375031a22322dcc90f10b20fb62dc85c707d92166433827104de133481d8551003e004447288eb01862162433c01f002203d442d80c3124a154442cc29f10b1064e0c9855090b709c413784cd207624ea42cc26f0782365405880b711d921562c485871341212e0858c5c905f07142ba909e9033094490a47df84e209b43ef47eb846210023f0c25521d11f7e1c483668ef309c41368a308e9f0a7c49d47038f2a167a380c25b20311ade47c9035126d1aa6138826b071a1b3c1a145c98b72171c32645c59cce39bc17c8de88aa324ac16985b90b8e193a297ce551b59008e0e78022899319a416744b3870234da255c7830efa0f5c4da83b2892f108442a886b092e1dcc628441387b21c3a0c6c6dd02ca1f8c41188bb031a3e143808135226d103e1d983af081b190c51341398e121c4c3c740c58bfa28d485940879b5a3c540f28e1e804709c4137873b076d00862ef864a8037006c69c84471e15006e220843f1a81004e062852d11f6004c062852900461314264808711e5004e0c1801b002604e401080c5081a103c03a8a6b0e42104c2208ef081af1e6c06b4411888e3bba16ac4b522f6285a09cc08b00420314206840f14d61c8409c40238aa2006c011801312a224e416a88e3011210442598b9f12811046062841111f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c73d48ab8866031a44cc127004920ce087810700a519760318fe6892b197424a48318eaa0a12241c4830a911ff618783131d35168e2ed85a28ff71a348b247dd8636387a3e5c24305d91eee3dd84b113ed1eee59684c516551ede3db830f05ee38123dbce1306063b423dac52d0c551e3e0e581c7004913be2f184ee8a37146c87f478d815211c23c5c8fd02251e1e11990be8f0305cc029474384b2039402944af906624746f144ab8a7e484a171c2e3098a12c44e4853f15a90b8e57289cb095e14fc56b406f85c60f5c255406b80de01ac029466784723f5c7b58667094914d618385348e7307dc029472d807e1642366c73107b61d8a34fc0a700a51a763748d268c6709540e183d9041d18862ef88cb0c410016002892c82a700140a94625800a1b3209cc0050271164e00291668b23001461a458f800a279a2c6c005169515660028b3887ef00141fb4503800a140a280c005145506be00281ae89d700143124493800a1eda216c005085911e60028898828f00140a340ed800a03b2219c00522551086002869c8837001490c43b3800a22aa1aac00520e90c7e0028f22850b00145b94267800a106a121c0050d3d09060029128825b0014096423f800a23da11ac0051fdd08a6002872c8417001480f413d800a236207cc0050e7102e600280f880bb00143c74053800a090a017cf95220100a6002892d086d0026536893c800b164c01780090052001461380b9027a25c4105402980a600a42ac805d041200bc08680c8805302e4004813d005e164c0148c27041710f45ef40538012156402e84f9175d002605c8039027a00bc02985910b1e164c21e844904161ff4004895712de312c64a85d91f5a2504422884118761f744508ce11912046c34681410d6a1bdc4b1420b8b26164401787fd027a02e421e858f08ea20e4640413d92e22f942ac805d09c632a408d80b9007200bc1058bd1180e25bc65a80530d0a1cfc09e420b81720c7c004413d81721774029855900ba16342c78285054502e605c802f027a31a463788c918d6124c105896f046a08a45db42358b2611e456342298ab201744b8802f007a332c086820d018e0d2c00a89ba841700bc09e8c69041610840298593153d082e017813d18d2082c02985910b262ca42578c6e81ef16f42da8626805f156402e84f70ab2017427a855900ba13e401780f706de08fc3c0858d0b2208d43c581b30a620904391402f805e03dc1b780530ab2017411f87810b1a164411a878b005a25bc27c84f509c606cc29886f70e4608a44b985db22d623843468441191100be0178b810ab2017427a8bff06aa00241148441180103de13380f71731099e07b855900ba13d41338009089a31ba1aac44d17fd099e2ac805d09ea31bc1148441190903de2ac805d09ea03dc004831f04cd03de90680f684cf113c5c7423b8866193a07bc23f046a2e2428081350366156402e84f704cd00be4b780f7005e08ec1338b88850b074c2c042678ab201743c0858d0b221e2c29884f50e4631241148441189500be4b7878b01ee1e04142872304521bdc133855900ba13e427a802f09c608ec02985910b262824503897308422f7c6448c690bb21ed2133c55900ba13e427a826703121f2c5ee822908822f7a133c96f01ee1e043c582670e460a1611d874284cf156402e84f5048308a44ac423b81ee156402e84f9204903de13387cb001225842ac805d0b1e164c41c8cdf205213d4418823b09ee138c2268b8b17562e745ca8bf51fee03da11dc2350476083c120883118ae2e3c0f1811318de03ec4dc42679f921c847bf832f0f0e08ec18e83b30bca1e341208235202e1a1c006843320620abc167811305b1082e029858d0b22164c5958421165d02e62ac84f500b9014e02983f30415014e4b780b900a6303c632831512e22fca05cc0530ab2017405c8bfb063613e45ec40b980a60c5c18c8971179d014e02982f312ee002487d80b881ef175427540b985e602e47d98baa81730bcc801844d18fd014e4bb87cb0632014c5d982f304fd014e2c78591041625841aa8ce112ee1f2c18c8c5f02361a3420580090ba602e4179803101ee30a413380910c661fec3dd8053050918ce2c785930c6620e462d40f792ee1f2c18c82f301ee400c62b40f792ee1f2c18c8a1518b6024c01880090ba60bcc27580f7050b3ecc5c540f792ee0024029883d0b1e1644105896106aa33844bb87cb0632317c08d840b05e61ebc13280f706ae0b14142435586aa30dc18c8bd4841725b4179896f18a6082c622831706322fe45eb902d0f9514064b88bd6841725b4179850104160a045fc420b92da25bc629855904160172322c01d055d14062f5896d12de314c2ac805d17f2082e18d8bd7041625aa1aac96d05e60d5418082ff05fa14045f98c0f0c8a2f2a280ca1f1efe1564280805c86ab256c183835512de31921aac95b060e25b41aa896f18a50d564ad813505b6156402e8cdf06a9256e16d896d0ab201744ad897117ae25ec1aac4f706a925ee90e802892f3002c886464598a61914607496b8ab201742c6858f1451256e4b68c4517b225ac4ad8bfb0c8a1f2a4b5c96b17b125ce5d58c7f088232524b6c96d12e625de1798f7e92eb002c7e9497392da1f2c189800905e625bc8018c7f1f6611345d5496d8ab201744b784f912d9) (q (ReplayFast.packedGroup 6 0x13145f1c65b06592e3e4fd837114e900865c78020923b24747364bdf8f5617c25eecbb705dd2f6616b8b9297af1e9c2f84bd584ba1e9c2004bcfa03219425e6c81f093d267e2c0899f0a0922fe61988bf06060c6c7584bcba0163e525e2c4f921092e6e825876291d33b4c1818e1e8fbb0c5c8d044778fba39d223ac47508ee2f145cd44af91d212ba5e4cb771cf12f1e7618f94978b121c6e34bc1816e0aea4b2c23712c92cd625c8c20840712e459a41fb840607ec0294bbf95522a641ba89fe977b2dfc32843d185ae0f443284993838a264a45fc8bf1cb9264e2ba89929777179c2c787510c9919062c78640976f04bc0958052914b22945544bb5959e186c5684bb38c7a11c25d7c371156d2eae3ce8722974b482c89349038f46240a320c6c7168918f631e86408997270455384cb15492e7e56784c515992e7679d853e973736e423f8f268987130c26084bf139512de5638acf096e271a180c301062e399a5ccc31f12552e5e374858e972b1e744964b93971e26ba0bccf151b9a078c71f400982f241dc00443d187a215625c7c5bb0b66189a5c5c65b20f12e265c48a3c92a325445284b8995022a1c33f8a76970b29445768ae50cfe2b025c0c81f09492dfe2f387570b1e193a5bbcb77062a0bf47044b779daa0c0c7114b7396e62ddc741847f1b012dde23d847d1b0d2dce6c18e7f090e3a4a4b2c231041d101e188896483b3101c0ec4289837a0a22076c25101d9027631c809c8cfb12c433e4b3b8d462cea190c69b06411b363d186cc94db1a8c5364b6f8c92191c16b801f0b9d2dae307805c84d30994134440988122f32004c00908ed2d9e18a83171c312d8e3fe9156928b00344a24b55953a28141b88aae88ef11d47a58dcd08fa3cb223ac47708e92d4e2dd80151fa500260048a2696a31e943914b1b9e963a5c7968dcd08fa243a23acb1b1e5211d25a6cd631e5a11347aa4b4b9ac6062471f46ef8dde017233fc3c50cfd2cee1d082ea967301ac7e94b2f8a6213a48eb4661838a1982481c72f00b91cf637491a68887110c6ab466197d6070c39e409d8bd2194c20e872f001a12a2024c0490139071e0e389028933198424c4b2d8c4a163c2f387510ca51e063c08cc120692cae2228e7c8d7f147c53e465f8cbe198435f89109653082c14a4b2790f2340c8eb45c38b76170c37a80f89643054c4cb4b1b9e5a3ca46dd4b19888e34123c7c08b0f1e232a0e6c1cd0a952c5e15a8d10962b361c15b8e5896130ae41598d9c949b15542b18a4c95e7026c21d45678ac2159a564d1d3040a0acc86a4a6d875604bc1784a6996322c5458d9141162d299e32486470d121a1c484892d0ea218921d8c3b5038e1f2c1d84a619d7636bc15a8e7694731cec8ac4a379afe39d42428e76946346fc81e4a2b83ba264a240c5e712821c2a23bc48508ee12046db493d846a24f2514cecb056a3a5a513cadd0aba293a511cff92246005421d45678ace293a4bad05512ea113c2258ef292eb34b42248d3486730c9c19c428185023e042d88974943f113c6804a1b88861114685438380560e0a2dfcaa115322a2455285bf153d285e15488f509d528566ea8e9f056a3b3a0d5c0050356014a4fbc9571d7e0eca1d6c3ad17d527d620d8243069125063aa86370ca5060637381808ffb25043fe83111c85279e28a849e93bb029c63149bb80fa27324dac3311855108620d8420855f029c15749b18bbe26824d7c5df0c9d20c62ef921f0c5220c432944b58f2e1c120faca39096a11040fa41478bbe3f3c8d8875b0eaa051a4d6c151004926a677886fd1e611bae3cf86eb00b9269e7098efb1e023bc47d69067233911d623a8dc893471d7c2f389a18b1e193214dd0530e461ba414d499f825a13824ccc64313311cf62c7873c8b7316e47d88fc31d1926164c28530933b179c4d5864c819710cc065499b883644524bdc9c306e226da47ac01512f51bae0a984390dd623d24ccc3a50555126e28d849b00a51a763d3869c932f001421c429380d60a4a4c9c25304212646323879f0c921d54378805c931f39c472f83071bc11fd63fa8cd5089a37124c6c005086905e62c084e302f1262e3ce831e9313470c86241a5834a2b02495c20b05311fd66da8dbd088e334a39ac6370e6a173a377c7f50dde173a3c8c7911255261e50b84b5089229624c2c5130a09108621085049307004c48847158b761c524c0c9811c5a33d42208e3693032604226843f19d5260667484471c4d1bc637886ed0b9d25fe28a904c8c83190402e418b8316329238ac5c30de91c2e385871500b925f631d85ce92f700740c0497784863dba1d1c3a3014e118a4b9c519030125c63aa875b00b91c7e388871f00b925be28a805c92db03e4156451b80e2146a2a2c5451ed23c5c21f8f0c895b398c4b684ad1a2925b621f84411a391cae329872b0b9d24b648487228347065c0d180528037006c4968f0292d740046d249638b1e1564329440f813e103c15449618152478a1afc60f06bd027604e90a692b708e44acc2330425255e3c1877b0e450816747820519fe113c74242058892112c68541fd840a07f402949418ffa37a249ec18100a524b6787844d1a752476776831b1c191f763ee8f1891ef1d5c20d48e18092031a0d5c517086906660d58199086523661ab91949197066c0d680529193) (ReplayFast.packedGroup 6 0xc4473a4abd9d960e547724aaf87be0bc2547cb4117ee39ba39ac73507692a2e4f28b6294cb0c3c18483111c4926a64d48f2e94bb2edc1744a45888e3cf21d8ce211cee0c6c78e42838c6e0a0c1d8835b0b1d19ae51285550ac62972250cf91094219ac21c40ef9f2a340c077495999820842270c1e520fd00c62708031006e3612270cde9006635da043c959010d08d610081f90469108621084e093c3175c2fb498d90fe2632496c92d003524664f089190892112c6b84a3f9c5239042268cee8d5f03ec357400583fe001225ac65b096925660f381e91aed199e252866712b123a6474831505fa381251cca6515dd171e12685c6944f3c2423e8f10893f240c2b981ee81df128424f80ef23e51446288904c841f08e4119820e940702948f149f786b20d6c1d58beb00a524666a5844f1e6d0bfe17f8de88ce319c402e40eb81d624624f9d1630b4d27867ac8f31089a359a4e1c40310f60c024dfc4a501d612a229cc77f0a7126665268a2683df1df40f74997a3ee20e24bdc65b0cb22a3a496c367062e22e244ec403062e0c5480847dd898a100a180c30122e11f262ef920a8ce3082c33846778dba12d63cb867709691ea63d48449089635723d4cf4d089a3562202c40508163caa3c8c2851f9d1e3635190ea8757014c1d58bdc8e1f078c6eb46ed8a4a10d2367c47f090e3c1234fc0c3166d12761f8849c8cbf02cc07f464585d643842c94643806a3612180c30122e5173e3c187890ddd126631c878c891b449c7ba8b5288ef054c2e744599cee378c0f28d7e880711dc3ee8e9b063237a2146c155203903b6146817301da40721cfc1ff11550d9e67691fd1e4a111c79b43658c860ea4322849280130d94296800886cb0d945c8800906ca055400483650d0e40745178cc914d50d961b28a450d0e002416b8c231762100c4f08c2106ce1d8455d88d1073e3ffa208c70f113a073c51c4403a06a42cc3768bfb10e50d963438a4500120b5c169852b06ca2aec7ff83a19406271c1cfca03098e2b321b2c36514f10d9e4e689c306e627021b2c9bd147a2a1c540836514e1008e127802286cb035488f40a381461a7a170c2e1165633fa170c43d089634020bbc43321690026004852902ed08c637e85d3070505de00490a900121ea413085a11fda1d8451789e10d0e05dc57983eb14d6354c6648997073e0d920bbc0090f5209842d08fed0ec228bc16989e10d0e0b5c1eb82311aa60b842b78a6b087205dc4cb4231a19a1d8461e823121a90ac628a8c06846315bc51f8791053e27f454a8375151505de00a81d081f3104415884028013197c00482310d0e26643d282d7003e0d9c1b586e902ee1c8c4f983a101f21262118c9e10cbe266416b801f05a61a0c533897b0d9e1cf45aa80b508b21584555823114211166260824f0b32222c447885302fa12345d78ba308b2033c7c8473d95662a941b88a0a84630dc455c4009933208c432f902313c2197c34389990f4a0b5c00f82d30be21b3c533873d15920b5c8668ff901560024563473d85a6449456446cf971e29ca24cc499063d08c61b582310f4a100233fc1650fd5197e34389990f4a1cf44f0892d0d0e266416b801f0cbe1e94169906307ca0f5c1fc86cf1d7e1c8c4ab86e30dca03245c4867f13ee29ac55d84391642005400b80ef094607447c884690f9226fc7ff49f793ee29aa4dfc9bf139e130457449bf937e159c2608da31b1e0d3c5594a239f222f3407784388e931e543a4492d8d0e266416b801f0cbe1e941698401045e2abc75f872312ae1b8c372892d06860ed45118a6a925b255c80b85eb0652003c4968b9706892aee6078a470162271a557c6cf133125ee4bd89c08c3f187c4dc4aad8a4210848884999933217ac34383290a6229ac28885150d121a0c4b18b2d0a09104677984111a59290e0528470940712f425c89c89333278434385311aa62bcc61e82d30f5634dc522868314d6145452183e507ae266486a8a3f157a2b0c50183751559290e3418af30f5634dc1698c3d05ae2b2486680ab1ff2099c0048aae93c31a1c4ba467f959a2b4c523867f157527165298375148526fe4df89c5139226e414f89e0958b02940294abd853e2a4433f8a968f232b0c4e28ac50f222af25c6ca73177e2aaa5b7c8f70ea2054c5b74a4585ae032251fca3f053e2912563cac7138e2b345238b8d15a500160a781f7000a0092616c4f909ee0d2a5dfc3cd148112565548a9f15122a944e087990929257e2b2895e8da31b0436885ce975f2e8c87980d5151d0d0e1a191ad06952bce5d78bbe91e33dd4147817f15e623c22cdc37f0b3609ea59cc20b167130a65db82ec9847096c3d5840098432a1453a837314e526661fd899900b90a9e15382ce983b0a142e74c15840e0322608d1ed1f0e0b3a607c0b7016a26e25a9c66f16a530361699122955f30345688375155d2d4e07882ce85530b143a5806f05562d4c1544c0d941626dc4f78a11171a281a604c5eb23d91d2e162874a980f01740a986f4980b449c16c4b978c761e9c2008b971812124a600c6d30ca11ae611c82ce8d672edc17845a78d72169c3594bff88b212325fec5e5206126b60af89ac97f7049c7df4bf985a6340a5fbc3171dd52fce1038988975f2ebc507837314012ebe1bb8bae97e30b2431f4bef8c722fb640f83ba97cb))) (q (q (ReplayFast.packedGroup 6 0x1f3c3e6817d10de1ef4447874f036a166438184cf0aa614dc5558f97154509e60198278860f0c1c60b456d85a630222a4c3810a35151e00780170111146e5cd83488a2f35a402d8cda89772e1c5b382b9162d12e61268de6894329d454289fb0b8e2a0223bc5170a61110e7b6900d09d510865898b1d163e047c58744118ee63432206c5e308390fc65f7864e84070fc425d820287e32c8c2628b24874f027c88042fd874e0bf21f5c3eb089e110a1f5cf47088a35c21dacd671eb2111c7a043a7897212ec58542fd95fe131458042f1888e36fa16ec96509d6259412040bf86b202fc02942af97ba0db2144c75b0ca10966188890e83fb0abc16741fb860223220e3c153087106be8e790270525068e59a8b9e832f0d3c2db40e38152038c5f54193979612320b9cf55148a358a0b8c09f17e20b441ff840d17d505be8ed8fa282b306f439a40e58bd6193a071c54708e103863ad875512e20b3433840c18a5e021c2018a56817f029c1d3920317b9020e34d812e810302fc08680e102aa264c05f810901c2020429181830a5614b40cd88cb0b1a24042a88855128e252c35b83f1129e24ec4a9879b0dba131432d861b0e523e3a040c0bf01060204070815504b2043414440bf8a5a038407180bf018209640aa85230cd60b5c07281b302de05c42e0842703250396070815501c6041c335819d03f607f40d781bf0a5a148c16b83870ca2249423b842081c703840aa825901ca46fc0d940e181c2043407080e302e609640ac81570195056643980e381c20434071414985ba29ca071c0e3037a0384335825905ae148c295819702b2068c3c39027238642f40e38047101e3df40a483450b6216d404f8d6f05e20f7c20841c7a3860d041a586d5126d068e1c58197832e2df40718197035214b4335825905ae18ac0d1419781c209fc071825905ae065c5e741a3840a474c4ba830920322e320cbc19d0a5a19ac070852b0a46038c12c843306de0b5c315810705a220cc0cb88a5155215b43dd910115922bdc2628af4832f474c102889d062a0bf41da80f91c09038e071815701c209640cb80ca81f303e469484491a4103e6227844b1db9038e070810d07e614b429180e10cd60b5c0a380e307ca1942071d03d02e2409c3c3825907f629ac28d8b0519922c84250860901422ecc481873b07d5038655980f9037a068c11e80e101c623ec084903c83470b5c8ff808301f2069c5599017034630041a541a3a3fe020c80b80f9037a02043c7819b034e14b429585231566096416b81a308024064168877d23623ee20d1c2d70c56100480c82d10efe26748d884eb0632461c45284a50f7615220a5c7b70b8903e607c81c70212232a07ccab314620b5c559852d0c56148c0e3866b04b205640ab814b16fa065c3a181a3131a038447e91230ef203e21f6c3132349071e29581dd1996071c16b83a3976219420e3cab307460b440ee8239046e19ac12c82d7038e1d848d78925215e1e042e483ed0bf117265c98237093211d42968bb5173e152677f8e991b9e3b3415a8c20838f0b5c2e481c6895b15243aa8ce281f303e461088b9095a0ad43fa436781f222e41888366956706c407241d796ee075c5e441c7838e0faa34fc69f171903960d480e4944b17f41678b53226503961c59023071614b429182d701ca0e1c4ce892508ed0ed611c83b48adb2a945208aa1049215b22dfc7830ef62eea1dacbb7064107d60fa85be81cb0674295852304b247fc07283f3070e0ffc1da401b91721fd415c801a93db055451284f513d919ae915891f04b219ac8df8a2589fa06ca144c3f3051119ae0d48ab28abb19ac2ae8a2495670e2c801838b03620674295852309f609641c382d107e60ffc48f83b585ae03d47ed811303ba16fc070898d080612bc17186450f0a18fc1da476f8ede2a1a557ca9115b22acc08f8ad4933f0d7c60849378ca224948f68aae8e0f1c1c54248e98bd247b233ecafd16062c0433e8afa85ff23a473382ff1ce9072e78a8e3f062a3a5a0e3c1cb038d157649b855d16611c560e08f6b0e2a2eca24fc49f14791bd605889d8882310444cf4477a35e1bd45bf439f819201141cf41f98b1e11da0b0c1f902c11086210850494bf0b4c51790ae8d3f127c1e48a54885b365c73942dd94ee2a1c53a82dd1509030e061869e8027004c484842c926f19ac52f40c3926e030c2aa8b328acf159c5c08a54852b0a549008ff316d52e062b18ae892fb1d1c1df40a5814a2e02170c2e118f50a9e1ec90de81d303a4153489984e22262137c26f12f9253e00f82d7129d06361ba818c848f091c83445838b0e160a5c4c60523f12c5686686cd0e39299675b82b51b5129865328b1514c127164e289ee96cf33e467e449f87960f1c54341798a721b343d18478810f021c0bc44218a72127c3d1842096ab18ec82b4b41824e31043c682e8966f2b9c559837514152cb615c8d97056611ec6cc4b2b8c76406c8664b09816629e21b2c36500b92b1e5e38b52958b1d643a982b10ab11e863d091b2919314bc53942eb8c76433484a8c29203504be17682eb025e403a297c8c9123a14ba24cc499158a12a2532cb0914c1247615c82b31b3523266c28e57056e39d218cc31914ca24744648de2923b0c341858dee863324745b38e71063237822e7c77d0b9d2a3e5478b41061a) (ReplayFast.packedGroup 6 0x24cc49780af00f5031626781d30306000c3ea885f010227041278aa31f46225c48b8ba70d220ee43a68aaa815f05ac11082250f32046c0e9818300061f6c45987d5097a093c2cc888f02fa222443b888d1176031420b87af015e117c07e90a1089a0abc8a840c58a12058c36d87990b32223445d884908a2114c30c8075018a47940f9828c80f71b6c3cc806b0236133c0e9818300061f5c41487d5153a02044e084bd049e17042cc888f02fa222c429888d117621bc44a8585126624bc287842502d22e9c55180ed14e602d43e8848b020201ec0ec416983a6060c03580030faa217c0b48fa30a1505a65558a9d0102270425e824f0b821664446886f0db6143c21184250f3201ac08d81d30306000c3eb88290faa222c42988bb112a1614499892f09a203b428586ab091103b620b843f0f5e1c1406881bb06f21fda062c599111a21bc44488770736134439288490442089c284853d0b06114422e85f50b5d01de0e9818300d6000c3ec88030faa2a7404089c1097a14ac552824f0b821664446886f02aa094403b80c509ce171479940c58a462a842968aa903a6060c00187d910061f547f0880902aa094404089310a0a3cd426785a30e9e1fc47418a990bfe14d47558edb06ae478407681ae80ef148c550852d15521b6c04089c1097a093c2cc888d117621bc499892f082e2de403b81690a0901de3cc8aa10d4e45442d5843f06de42dc54c91cf018a456c745406b953a02044e084bd0a562a9412785c10b32223445d886f02aa14b4291806b15522a8435384f709f61e648a885ab1c5610fc226836f1c6a42dc67980c5153101ae0aa8a9d0102270425e852b0a5a148c5528aa915421e6445a86db111a21bc45d807700d60dbc0d887050c2a260420f90b7070e2a62035c077153a02044e084bd0a562a942968aa9116a2234437852315421b6c3cc85c100d601d43e88a7280d70554128828d239e409c0b1850f083e2604315806b001101de54e8081138212f42958aa50a5a2aa445a888d117621bc42487990b82148c550815504a2105480184f51bd6392403b8e150dfa115c723807522fe27b203bc6db06de06c43828cf30c2e111c9048077216e38d43ff85fd10120a2c6f845c582aa2a742e085c509ee13ec71545c58d4e133c54e8081138212f412785c10b32222c429888d1176060c0e98933125e000c08d87d510be142c3638ba715522a8c3cc850d09ae454430b8619091316bc22e84888a1b13442918aa08a17074c0c180030faa046c54e8081138217041278aab0a161a443a4450b90be1364392874882d3133c286850b044a05a40b5844110d235422e0c5610aaa2aac48d8aa2896723d4051435b8efa0d6c3e5414d87ce15fc3d1825502ba1b4c25991b5029a40a428d45b9937e20e22dbc2710ec6194a138c6370e550806093827101021e2c100868a8b6b17848dd459183ce000a2c6c5db005a46da2bbc02b06361a121c2cee7070a3ba42bb844f1a5515de1c28ee91dce11249158ede89df18142774385870a15b634387c8870b3b841c28edf1dc23b9c5b884451a550e1621e8ee685cb1ba45d5408b870a0b92044c0890102022a1aac1e500050686006856d224506660cc8c90832b00f464d8945110e0d520bbc9b5040e06840ca81768a8b1bbc0e3406b80d6486a29dcaf115f22bd44e8867f1425125624a8aa3153a116c54f45278cce3f42177c52723960bba293c959042d12e628a8b2088ab2d6c5a9866f12de17f213cc033231a09e221ac5db0622461413d44298aee1cbc3d18d1e86db0ff402942eb85d602fc59541fd8472070c0fe433193ee30a2157c0390bb214ea120c79f0bc21d44323868111ee30720c0c041242105e612082ae82e31994861415f863e06020a8c98b019a1a7206bc08d19ad013631c8b3c8037006c3cd8cfa80372b943cb8ae6800b13e4468815f003604d412e836f01020b5c16880050c5614c427e8a6b08ee1454681817906620e0419a8151037a035c47e805302e22b24026417980360974040839110f209c4093868b11fa1ce43c5400582be006c12e8081071a0e2439084fd0a4229ac0bc8019002e25e43c58015000905e612e8081086a039c7ed859103ee140a0afc081197613e4468906107e60b44084810d202a2e0c5ec813506de0b5c07a84fd09fe13a42a285b914b60c5c0af8381071a01342988d1b0f12448c171852e82bf234412e808105ae1cb45398aa7154a110c262891c81af0974475878a809b020416b89fb150629d4540816501ad006e21483f3007e0114168804b009a002c09a836f01020b5c10d801b13f62a0c5388a730cb6057c1c4871914ea059406b8a811ee21bb449640d7898a035a0afc2d7150602044fd8a850e0e057c25c8a8082bf0b5c5418797010227ec7b88a7b0ece1afa00dc3ff178a10a4040800b001e0114026803f00960fcc16b821b09fe006c1c884f905a20974298815f0de605fc681836d02f23f6c8d884368037148422a84350035115612e8fda88530044006800b1359057e0af8b2f07210fbe0468aa51382131c1278a9900ea10a454480d502060fbc0be8aa1111e22d42938aa888530b4c55289c1098e093c03a8aa70f363d9c2148a9f224e22344378849011a2a944e084c7153201d420f8455216e22942938aa08a6f195407f43ef82da16141f7824f0206)) (q (ReplayFast.packedGroup 6 0x29440588a82866f013c811433591aa2442197c18906a906360c687ce863b179c4798138860f340c5ce420f809e3eca0d0c2d7010228320ccc19903ce07946d841998e1e3c6a0b7c11b02dd061e6dc81e31e0d03e60f381e31bb102467da810d0331013e1ef804f065e0c7419b90172052332c0d0902b004e0e942868509030e1a1c8e990d5041e024415b8a3d17b6246407c8395060e274c40e84bd2315083e669844919b9061e19b831d065e013c1ef81a12056332c2868509066a17ac814901700160e9416c8187071a0e0424689e523a6083c51e89510a163372107c20f0afa1322286d02b066a0cbc02783df2052332c28781870a19143e19a832f009e0f7c8148ccb20561a1c286cd3f23a6078c669844919ad14266918d471ace34f468b839510fa3f9418344c9a362193416c87c7099105ae16b85eb04d624940b5804888ab1b3c51343dfa0520cbc0d0902b00ea115416b868721aa474c1c583de88ab40a403a83a50bd6193c31c8637172646bc80b800b034240ac03a8a6b05b20ffc22a843687bf22bc15b8fff089e112c6de404f866a0b746659017009e0cc21d2c3fd1fb60122198ca3f23aa28fc2278330872f17947fa42dd8d0e061a157cec31366402a0c3c62b071a3dfa063c20f05b900ae1578de900563412030c3a50a5d0126024825d05ae46bc10d80c720560184665910514d5031e16b865121fa0de402480a707e614bc284404985ae0b440c38381071a086c8648651124a40a40868107014e0fcc1ff825d000a0e5c1a48bb70d66146c1ef8049018d0e5e16b8c00830f0b5c16890c92052041c1f983ff04ba03f41cb800505fe061a1cbc2d709220b5c87e8650830f043408380a707e60ffc168825d01020b5c5398651219203f417f903b153e27fc5448a9b053e345c75c8d0f1d5e37dc0c38185072e231a284c50905ae0b441c6838115060dbc542897b0cea29d2284c509150229cc46884f707e60014201450985a21654284432d92f60cb2285c2b71a39142616b80f508ae2a045388b8b1505120e2f4805909ca120a095c2d705d2442c322812b10fd140e7bf819f175510963af842486b71e241ad44d197b20232074c66901d1029e16b80a6891707fc39c448984da23c2139c273165911ae40f8a22850718d4141446585e6270a1d5c6a30755117e3cf8b6e88af27ec04089bc88a71cc42bf83e1107511461248563016e3dec1cc442384461ec2156c0a305590fae55d8a3d161226f2052c471014a11aa1dac3eb07690bae47682eb1436287a175cb191d1106860d09016814f0b4405342e78a023ef2053c0a70ca1097e5448a4113fe2a9c552865b048a0cb2053c423014e1b3486640a78c761d8412f82ad219a2cac053846505ce10b431d909504ba0baa216c76103b10f462e789090a61097e3b080810c760ab4595801d085a12cc12f87610846020449284f923da14c417685eb07a21c441a5442d8c760ab400e87611656249417683d10a320974051442591ee1a6c1648b2a8847179c8f644199fb23fb21f8c4f511a10ebe2f4805917d90e961d2842d08920e7a1d2c3a51b2e0acc15c84491b3d0e961f4844914c90e7e6c48e5b056e0fa21cdc2d70f4e2f544d1872286f30b5c248436d8bd202521aed05723d61d2c053835d06d90d5e5148dcc866333d42248ce885e311ec20c42af805a00dc677428d9c361124711428b85163a642ea8e808517175c2ee8f2e84a3131c8ae8ba2847700f408685d0840f0f9401041ab83560a2c71741ab847606ac2f1841d0016081c67b82511c8611144ef84911c72039c30284390a422ee211dc1ab0bc60944294823a835706ac9158cf6835706ac72542518d0e392c12881ab19ed0946128828b9c86112c2248cf7040e392a128d22b1c5d081e1038bd90bbe1a1c5d282d8840f2dc47178e43184e10f471c41f38d0e2f646a141cd807a17420d5c44f1c85057617b8384819b335c1788dce818f2b1453540c38d8e2ab2050c56f0a6101b62fe8b5300da2892022c0c909f201142be90cf0ca1011602280c702aa324427c801f11f20e7c11e81ff040e07dc27f84fd014214e404d81ab018646bc06685030a423f3c53540cd82aa0942061c4f909fe14e40f7823d02aa19243cf82290ec616dc0618b2f019a2d441ae8612818705743cf81550a0614841c885f08143011406380a109f2007c27488f9039a0e7c11e8c1f02ba081c27f90292382194421789db051607cc5a089c3018629a455e8f1485170e7c5178cc902aa081c128c4f909d2475c36588d10a61089e2d88fd28443284455c837515dd082610480c884030804574855b159908062aa894883e7070c5a083ae82c31c6c38689b0824b04940b041d98f4605a20ddceeb1e2e1bf478c41af864a08020b5c2d707e105a612e840082c7021c51e40fd84860cc2076c75f0ca1016631c8058818b0b5c54140af86463eca03dc2990b7a1aca03bc6e90c460e941ce817a80d7418c5534003800614ac5524003815e2aac2bf807b03a6060c03580030fb2200c54e85c100ee400c27284fb1d3a168c7ae40af80f62a7404089c1097a093c2e08599111221dc446886f02aa14b4554852315421b6c1cd8aa30aea2d2448f807680f701ec2968aa880f72a742e0806b018a046c0e9818300061f5442f807b0a1a135a03dca9d010227042e0806b018a) (ReplayFast.packedGroup 6 0xa4c0e28294887b384c21e8d750892247c707443d887a1124707844f1c2e40ac6f086870bc6111470884f50c0a38547e785b5090a2e240d585db0d5e37d48e88f95162910f621e8ce4889310f42258ce4887b11242ef8b710d0e482c7078e11087a384a18fd06d0d0e42c47de8621059a1e9c18f446f8eae0172224ce131c2e48ac2248e0e88db1a1c2ef91ec838709540e144618d12027222fd1c1222910ae2628f66885318fc1fb43ab814e14ba052c0a503dd0d8612283771ff90c7631d82ac85e3191c3248683058724242ac41718cd219b415e85511222260c2f38170853714dc45a42998ac22b72146c72312ae1ba459442578f320942129cf151e323c4c73a8037806e168c40287db0ffe217c18d86851f46157c7d44241861e125a11ec09f222d08ee10f800884570a14313421f84163f4a106c3610c1e0a6400b849283ab1d443ab80a500ba18942f38f86814b02943af875d09fe085a052c4ff03aa464c3c4875f0eae029412983bb00921002052c0a50bce1d7c3ae895b0eae23e412a8401133e0b620eac6970f121d7c0de875d20fa2e9c39986390c1a13cc2938216814b246c3af81bd0f12117c34b85e70c8e1b4c37880a508be2d84811875f05ae1d74363857d09fe085c8e5914513b60b4c17f849483671d443ab82410f2100d601a849c82ef00d444d413f806a1fe2085c0350fed030e4ab8b98813b1a0c3af87610eaa192431c82d7003e26444b886ef1212027441880c3094a38041f9823914861b341f28f97026614c4811823d0466007c2e581b309ca261c1f740c38c920b5c00f86390eaa2644237800d002a24ac1f98089083a002204ec7550c920b5c00f86390dde26440a98f7507e6461c16b801f00121074005854481330b5c00f806901321aec3a8831c81331e9403487090b1e179c3294069923e01a2048c04504e501a63438099071a027431b86870f06026404882d706de03248e5806920521a0c3d2869d07e620841698045224a12bc618810b0ca6258c48180c282170b5c3248ff104ae2b2429d409d8d0e0264341871e81330b5c47c86830f4a0262034c6830d0e1e9416b88f900d202664ab8b990a120022034c2d723961a0c3d2838d07121f2a01cc0fd095d00d601c809d006a18140ea4065861e062409f40398216143c03288db00721fcc04c803d00d227c2032c8c111ae083401a886b00ca237c47287ff10be13540bb420d806a17bc7e38098813b1fcc01cc03502ee027446e803909aa083201cc43f10c2211c01c8035118a2dd446b40998132083603288de813300d404c817789ce216204cc03509ee042c26a88631102105443385870b0a026491488ce821700d427d88dc813b13ec01a406589fe00d2031c06500c6122a01cc58b0b1210aa01ac09d006a00e440b886710b623742ec810a813b00d401c881710ce216c04e84f5119d02762c3858508fe05dc23040358072205c2c485850c72219c01a88dd0bd201641b6809d083a1e7c005800d002212a48f185730cc61bac3778e0115b100d68e888d7006a1cfc10688cf0ea61d643b081bd109618e421f87f30476200c10e844d10d6236c2f5920500d2151201ac6390456233c32985eb10d600d411d8803043a239c10f884a84771ee442e84e310b108ae01a85870b0a2694243820d108a21043a388071106212c2b581e511be27e443588e7043f0fcc460420d8b0e16144d28487107d05de42787b9110621742b5885903ca13c446f410b88fa2f84230409990ce233c24388dc807305dc08580391f96247c46e88d7021a113446d4039923e216c46e823b10e2026442788830f722144403881702ee194439f885d10b2087c4678c7d09da212c46f80391152083210fc5870b0a11ec2b4410b82ee0a3405680c90ca2042c3bb8587043e08ac3b585850afa41f45b687d313d50a360bb91930ca210a40644177923e05dc106d02910d505de46e868711ae08ec43882d7102e00ec146829b10b602644288f8d100e20f445488e7109623041068177119e0bc446f429b85ae464c5a780c8851b1a0c11d887105ae162c2c385890b0a0a344f189d713d227ac159884b041a136c04d846d0a090a3646e86870d1208ec4388673015a042c10f822b02021f3440a82d305360acc42583f3051a230214dc58515010a3601d881711ae174c3bb858506de1bf4286843f0bf61fcc46282c300e60a6c588423ba24a0b4c05680a7051a0eac04f88e10c76237482b802f0476236c4d7850f889a235a1d5c10b0eee162c10f822b0ed616144f187d316bd0a3614682d322490a36146857d0ca10da63c183ab06d1070e0e183d90425143637e90db11cd142e3c285411f21126624c8474832301f4125888d111e1f8c0be8191044a1042182cd8b03ca3a8a181c98f060a06ac1818384860b0c144914509821a2532264cb7d0676013c2004497862206aa22ac65917ce125c42b88a310de3edc33d44118496431a1a4cf6b085d0d1624882d713b509de126824514c509d66f3861b098a1042000c835106e2034401827704ea169400082a4851b029c06442738692013c1a241f39c3e07cc1398ce724560a32139c1f31c46113c70f41f39c3e09cc70d81f30896339a1efc1d905b107ce34385df17b207cc90582d9224e3fb44f2427396e2339c2b68e1d088a387a091cb7314c209cc22a812286ab)))) (q (q (ReplayFast.packedGroup 6 0xb5c012865d00b2018205cc10d0119027e18c834b0995023e0de808f013e07dc0ff8899004a103c16380b881f71fec2d140e18c0a3322048c5e520d5010602080670111006680c82330bbe024403d80188123406411982d90cde3f2c7c8402b9722005c01585b10bd2279406483eb1b9e36e421f8dbf18323ffa015c07b2032005c119801998220b6200bc08105a2012412e8091083247d45c8875f2046005c08483790e5a2d8c12f4017809247d4811809107b62e4420c825d05a201ec3d1801904ba01245c8801701220b448648971124a46bc8fa902307b61d7c216841901021e8c5f9891f238646a40838fbf00562d5c4c2402b92e6014c21981d123e2144c21d81f48033005c3af842d0102077408991bf1406422400c812b235e10dc5c983450056097c27e8366803302046a9836b0a61005e0058019002e42f43c5407b8f4601ec168804904ba02445c887550416087c59c90af16b101ee03d806705b20c7c66582cb059a46bc81080e11722047406480fb0ebe0f943b0897107f20d8c379805312c248ac046808908ea14ac01f8bb5148e19f44f28a8b0dea373a07dc701011903861c3808c80f71e8c0a085b30b1e01ec10d835f233e038203dc7a300f605042c7863705b20b3413682e712fe05643af83e50ec2408c53584fd1722139420c80fb09060154545855c82b30b6403d8141172203243d1858f12fe18dc16682e70b660b147f6901913ca08bc0ac820d14d640ac27e852f05ea0d04539407b80f60b620a0c9af0c9e17a4070c61114d5024602481d880f7182c30782d10ab223444f287a30c16183c2dd80e1030a082c398828f02820b4414882cb058a156446886070b7a06643648bb106860ff403d801b0942024429741998c16183c0c287a304161cc42dd80e10b7a0a3c0a0846505a20b142ac88d1153e29cc4e08aa7154a1cdc29741418282408a0c2c75108dd028e2c790570146118c16483ad00a505de16b85df04550506194901704e6003c24941158eb21d4c0a081770bbe04520bbc5790eb21d4c27a908712ea054c60c8177235e1d843ae873f030a17a42f5908712ea46248c3850709f230b418c82031e023bc477d8e6f134e105c3424185924a46bc3b081bd1f0e193c2ac863913ce11aa0bbc761037a1d643a986490c8e05dc33186ef09ea421c4ba86eb0862461a0bbc6250b9e0ecc27a908682db2b1c0a1c2c5091905060a087530ec206f43ae8501066a1a0449241418eba2eac27a8975143a421a08ec6510dd22ef417241178dc205b486590f6822b0a14314410b82160fc41a2410b81f613d4272800716c2198c252823902163e5c1b6410b81f6001c5b086630b7103ee00380fb07e230144f240fb87e2001c07d853f092103ee0038059227a0b4486440f980aa025e1008acb05322b8a049c2e90f1a0bb202ace3f1dfa3d3c6b18f5504623d5a015c49114b200aa01cc2f300720c62015c55d02e5004622384451c81001e48f84f50bd210740058011000e25040158689051100ae0e385150c4a24940fc4007812e40ac27e922b1ec613bc27284fb000e00ac02a8093062e1d1c3424093835603e408d831502861f64401831522aa224c15c8dda80ab13ec81584fd09de48ac04b84e5000e00ac10b81f3023600dc6d98f1f03ca175c52382a3090a100a015c21700aa00ac22c8a37148d01560d583051b16291c2428e9a80573d8c02a8ded1ae6174c0f48a47090a00aa02ac11503ce174c5238d89090a3a62003c217081617a420e800d20563d8c28b80071b0e39dc6f58ea31d422fd40f1811b0d1a174c3ea8a4710be3e8c26b85330a0e12a42fe8e931c9e024c22e8264800f001c1d88315062e06aa003cf63083e001c0f98f1d1e36046c2d186850d1a176c3ff880322ea217c4508fa309ae1f14392914f0df63fa44364007800e06ac7b08dd902362782003cf63083e176c003811b00aa17dc3ec8dd710064822003c68d042e3d8c6bc8e470572257448986fb0df210f451e86850e821cfc6bc821d0ffe217c40682b917d2176c0f081db078a304c70380fb000e04748f78df9054a0a8431882bd02ee236415f8ea681f735e42ed868d09b2135c2998507095217f471d8ea700ae102202ac68d0816046c7d48bf5022e05040cc81df1786061490485770ffe0f3442f86a11f46135c299914f095221d46e480550215025e272809709f648ac2f4841d0a2e13bc7ad844f1e9d025e91584ef09ca025c6ea8cd9089e372a04bd02b09fa48ac27784e509f6025c2428f511d2a3d4c6b08e3d03ca0c6c269880510061f6c41b832f1df60fcc12982b90e8e0f5204bc5e9083a003491584ef09fa139481584fb012e3a7c7228f5f1ad6079418d8a47042e3d4451580fb13aa276450a83dd08c5025e27284fb012e098c2278f5284c7025c27284fd04c6291c0f2844f1c79098e27e821703a6174c13184e50bd210740068941168612a42278e3d1e920c6c13c82a3056a046476492071dc5098e91584ef09ca40ac2248e94812f17a420e800d245613f4272902b09f633c46838d6d03ca0c6c2eb8a47042e25045a184a91ab60a8c13c8119056a34949038d18805700ac6f481151ce9015602a809704c509961328fe28893341c2278e9e864b0c94620415d8622057214ac8091fc2473488942078d0e081a08fca0713fa282408f8a008527) (q (ReplayFast.packedGroup 6 0x1c344b8403185b206542a383fb012a00c434e817112ae1f2c09e86b9076d00c606d8031013d064e31d905713ba232a06dcccb13be2d8a04ac2d9128a332c23180db033200c45b18491224e03c43378193146a0da402e40319996132c55488a5006225ac74c80951d9a0ad42ed827d00b2274457a8af7100a26a41df88431349066616c869d032627945b183ee81b7151c06d84cb013e00c47ac8f011d361bdc2eb859a81b72d8c06d84910cde11e206dc1ab070a0be4181409f899622947ac4095857a3e544f28dcf1d32390476680db1e99018e0d380811996019c7f683190696018c4108c230e021dd4452809f06960c640dd8f59154e2704555897d1549019e033852b00ce0254627808c812b1d7423990e480cf02543288067028b06c4095c02f0119019e3af809500ce179c09583df011a0424608412b8ebe1c0204ac1f7036202543ae812b010a139c8f88144812b0b5c0fb81b10d0e179c27d808509ee253432980950c6e18ec23a83a109ce06641ab8a7883ef0b5c046406780ce297c32840678ea2019c3ab821f05a21d7c04690ab0e0105162f381ff028a07dc16b87130e1219020ffc4ff09ee48ac0ea875f03b202344a283a1222e06b40cd80870932291a0fbc4f72456025c0a282d7021a068c8c1899d05e62c6a0a2c09709fe13dc273922b011a0e840c18e971dfa38fc1878f2d1d2e3d3c0a28e3e839b2d8c00183e30695025616b808d025602542f3852d05ae073431c894508e202340d388ef03bf0b5c0ef83eb074225aa095c64902561c020f3c2d703450276397866322120274234879f00ba007c368860d168e129204ec79f013a1d8a0aed1870bfa002204dc2150426026c34a405387e624e40ae80531b1500d601a8ae70f5a09845428ad103ee294c05b81df15d6079c507824503fe2bbc1e68793104a2b842b785a083ff00d44b38ae683bf079c54281f714a60b5c4e68ad1016e12f406481df141d07de01a85ed15cd079e01a852b15cd077e04689bb19ad00d654281e70b2a00d451c8aef14a6077c57582d7139a07dc011c02317a6088c49a888a83ef077c57582d7139a130456841df806a2bbc0f38a53150a0f343df8ad0806b2a140f38a53006a158c5684035806a2bac0f38a5303be273484d80b1078e21345548bb11376283a0efc1df0f460f6c017816883bf2b0c01a8aeb03ce294c542845115a100d60f38a53150a00d457081df078e2aa40fac72f0ae624a20efc2d7139a2b442608a8503ce294c2b180c90162077c12381b715860f6c6d641df83ce294c11185ac806b0b5c4e68ad109822a140f38a530ac602c40dc8035048e03540ef403583ce294c0dc82d7139a2b442608a85016209241e383c115522b0c5d8806f141e2adc0b2803503bd079e56881e715d612fc0fa808105a2283c5c58a9483eb07dc5778ad1150a079c57584bf139a093c05a81f5073221341df888b10a6113424741f7915a079e0fb81e717bd07de56883b907b20f9c5618aef0e4e1e542b09073119a22440fc89cd010207dc507824d03c107e612784c1215907de16b8aeb097e2b420fac5630aaa294c48d8ae083cf0b5c4e68ad10982093c12a82d307e62a1454a80b501aa435c3e6817d102a223c0f08aef0d862b842aa859d0ed20b0414e829f21ce2b0a0f0c7951849077e1698a9483b7283403e89ca83a30f34124856520e21dc47f541c7997608fa0dec87b05dd06665668ad3012e15945a18a4681d32f8c56640c1810e085c2978a3c8147085c060405b8bd2460481580a30d0e03a40858f9d083a3f0400384fb09ea13941da82eb019a0154583803700b600460088e3081d303a41f985e920563e74085818b8a5e29e2074c5e9083a003460680a38146194449f8925075e005a051c93f0bd246bc13880590c9e194481588e905b23e5403d80e91822238411c8a79096e14bc1f9876107ce10642a78357148e250c566408f8f460f9c0ea81ef0a722d944ad80a3059d018e18c834b10422aa201ec03d047a0a1c031808e82d71b4c5394159885a11ca0a0cea90bfe3c82075d18308e9014e17d8d7a80271b14009403380a600ec0198db880a7190c740402581d600940298f90825718e432984610c9d0476343802082273fb401540a98e121c4c4d040538152014a082c683124903ce4ef8b6113b5039e332866301e502863ca80a101ce0b442ca804281cf01244de40a18142039c2ca80431379039e16889bc81431e5403e84c7227e13342e68889111e02b451e882d02fa10441118225031604d417c830b0c66450c53b4049898e064489f402f82d60124089802f020a234408e80e701020ffc285851f014215ec35490bd038d00be08e802f06de020416b8a8113f62a14541824d04e90476294838d07e600bc38c800514e60b5c17e84028227044c294802f02260e3453983f305ae1c645408a83000a1f72089c02f074a0b5c383811305a2010a089c07501020b5c1b785ed147a27ec5428a83048a1e5c7cd86be8087020416b8a8113f629c4541824d17c900be040804305a2012405580e7074e00bc65d83a480870204089810d07e6134402180488227044c1d291d90092039c1ff83f304ba0b5c25283bb2326194402689030e5e1d8c2a1849a82270e941f9891f159101861f4839f05660ae46cf40438226010c0304113821a020475e8cbb037a) (ReplayFast.packedGroup 6 0x294405980c50ae62b7c2338a82818b03246e6409d954e00fc002803913be05542bf8efd07e6408c0e54077807e2b9400d80051396012426687e706a900fe4b38650800b19440028a5107ce0402002c09d154e2a0c0d083c7027600fc0ec800503e500fe0d0809d154e04ec0e9808105a201dc01f801680ef2a0c1ed8ac115260a7c1f9809d154e068421e899506e21b1c55a82410dd201dc2818ddc802f097404089891fb6005a04ec02f23e9025e2f780e6811300c4535407985d2037c52e406781aa095a01fc03f011208d44bc405380a60f8400f879d0eaa054c2908a6708720b6400a846300d9014e296879d0eaa054c3b0852100a610e48c3815d12f214a403389df20462d8c5a680391539019e8ec850080a71e74290875502a610e400592268073154c033805307ce2e443d18255014a027404b8039023e1324153821503822ecc27e8463024500e6033805307ce09542a98213037e085c4ad8b91013a1e8c0ea90290a7200e42a48078812f154c033805307ce2e4404e857d14fe1554540407980ce014c2be8a2d1549014e2a988d100ce01e42b08c4f0aa6025c4e488ff038a255455280c506de03440aa815b14160ddc01a87a717ae129c60a887b00a503464aa8aa504aa070c1088abf04fe2a040de80d305a62a448bb829f01a222fa069c36f0986052a062c1c512aa2a9447f8255018a070c109821104fe06f41f9830301a3194404c845e818b07140ad814f12aa2a944e480c51f5603443f0805395023e0405a805281a3055408f8c2b019f2f7c32840c58826307c15340798aa6234403c8650813b09540e287e1023e084a03ccc4f139e154c0338097150e02d40e2895515562ba404e82d3152e036403c409d8f5609540e2895511fe0a9c3f08211037a1324029c4ff00a501e604c803480cf019c03c856680cf154c033809d00f2266406780c5139202cc0fa8aa50f461cbc064902309ce1b343b18fa700a5033e06289c9016607d455287a30e5e252c82791f10a9a08e406480cf0d8201348f187330cc6054c25240cf8e5e15340e4914d03ea1e8c3b1902300a63efc08288b6818b1cbc0408a0b03ea2a0455280b702760f1c06784dd09be136c56c8167018a1b1c41d86cd1f7e2afc0bd81b70e7a3d0a062ca0b09b62b640b38035018a21d43f48360819f2a0405b808114160914397914d0a9a2afc0da81eb0fde204c5e0829f05a22a42062c4cf09b644ec56c409d80ce293c03cc55311a1019e2b18a4d00f2019c4f782d713720fac06484c105ae01f406b406793de09343978a51097e027421580670f3a1b1c0bb80c5005e1c8a062c24d14a210ac03385211496059c446886f0db21e2487b8c51083e14fc524409d94a212fc4dc89ef00fa023406483eb19ad01e62b180811372093c260852d00f229442158067911e229c033407981020fac2a98a4d0ac626e4260852d006a1e6412782510b3e01e4112888d099e136c4379139149501e68f8809d132d019e4a8867914a1013e540804f14f2130425f80c51379013e027857300ce26f451e8a81150e01e453983cb14f21e54211911e80f328f45408a8717a6223c0be888b0fda2234411879500ce26f40278249124e29e41f5911f03e2197c88e80cf0446089406980d501a201e453b8a7b03da29c41eb806f039e26cc53a82db022e27ec0c4813706a60d4436f8268822f2a0412d817505a629f408b8a8280cf013c51e8a8104920b5c5418573150e0b44538865b121a29e2027ca3d150209242a98a7f0372160403389bd08ae0b5c0408a830f3629e425f888511161fb4092813d14e60f941c68381009e128209eca6f07720402092c25d0f4610048fa83b914de29ca080c02f03b1019e07a8581147a29fc54082490aa629e41f584c102021d943b687990f3600d454186c700ce22f443b90a480cf06e422d8a7b0cc6019c53a8125048e04fc1dc8165104227ea092c0d5024904065408a79098209242a9859d1116223c429817d020243cc06a8a7b14e204c65ff8f94824b0b4c53840ff82fa03fa08fc02f00890446098903322d9004e3ce8012802f0b5c00b41098c760d7204ac7830129038e31e80e281cf1d7c19c40df85ae039a03bc38900ed01c6038848881b7057c02e40b9895a152a04fc1c50e2902563be84b880cf1f7c0a840438c760a0a018c14500ce00c4268808d05ae044416880430d3a02546a98307215e01ec8d840958a624204328404380620234168810902220b5c75e84d100ce010c5ea839b0f4e3afc48886e3143a24f429f80172456128c04682d71d7a13446658067012a00fc80a84f9046a049446883d706f22e14557811f049a0cb204ac96905aa2a6455389ff15422a2454f81650962037c22a40438062023416b8ebd1996019c02180950cae249401a896915e60bb41818a99154e229433b4095808600c404682d105ae3af46658067012a1e8c3284095924a0252021c031011a0b4408880a705ae03d475e80b91d4a332c01f8b83038e405427c823711a214c4274851d0efa1e24021816909560b8c11a8017225a0d5c4e282210aca2cda04ac03512d21f2c579830315322a9c54488a50dba12d2031c07b0ca100c6296852b00621a1c0408063032a069c66580670102077c1d081cc806314ac03180210326066c0d681a70102060c03383a3006100860a391d90042))) (q (q (ReplayFast.packedGroup 6 0xfcc00e8403042e021c520401d8ce60e240288977004607ea007c02b0d12000c00e858f0c4a00043418337005e00d41c8853105a60ff41f9817f055a007c007804509d214bc59380490d461b3443d401f830a266a007c0a3080602b4007401d8e22241c29840018d0613e400f80030ce648340178001011a00742f4838d07e6014403c91d280a30e3403a401d80021a243888962800300bc001808d000200ac00f8689066e0dbc01a83f305a60e044cd80490806003c910801c8003007c029863700ce000c018839105e60fcc1fe82d30d120cdc906805108ee13dc156827323a6081486a8a6d0c6e019c3c1896300c2013c0e985751fe20e4c00083ce80a3483402840678bd2194a029c0030d120cdc1f9839113ea483402e82b100a313d4044401f800600bc00f86470c921d4c1e88624807f16fc385402b83ce0e82009c013225e476437289710031004e01f879d05b2004c31d858f01921b9c036841913be00c41f580cc8027007c16c879d00261c8c1728b950bd200ac1f28053011100ae7f681ef005615cc0b640138ea2004a01fcb9100a20b641c4803f028601ea01fc0510d8e0b641fe9063066e0f9c01f857d0f3a0014388858f00ce154c2ac89250cae0b242cb90e708ca2a92033c3e70a72023c0fe811f0429014600f82f1003e1a0c03b8099042e0554339906300dd00fe2be801f17220ff41f3803f0d06026432389db00a2026c7b2834880a3192432382c2807f15f44ef401d9a660fcc19b8d3d05723412001c1a900a200fc00182d307e61eac1c5838f04b6067400e80811f021a0c4cd875d03aa2cac2d080cb00d5007601f82d307e60e2c1c3838f06421a6c00e85e70dae448c0414061812a0d9456440518a5600fc1c5838f00a246f412d803f07160e3c02889ab05a60e1c1f9819d055a1a9c1b781830a4600d4540845714fa05245438799049e0444618822d12bd01460ce838f0a4602041c3838b007e000c7c082d307e61eac12d80a1010601441d080b080a3000c040825b115500fe291806100a2096c1f9838b0f560e1c0018f81071e14ac53984af007e416c51e82d3033a0dbc05084af0d06090c09780350ede2a02030c19d010242ac028838b00063e041f98387071e0b4c3d5825b00c2148c050406189761a1c030844f0a5d0146001825b010206744554003810242ac001400f954a27040338a888007014429581570a460e1c00783f30f560e2c1c7809306420204064902909ee20644ad809f085e0d1417f800281270fcc0408051019240a412d81570a460b4c1c3800f0f560e2c1c7819d0142024c257800280a30cdc0ab82d3070e003c00683f30f560e2c02880a50d06448c3e5810b016307ec17f852f02d502960ab80510a460b4c1c3800b001e00341f987ab07160e3c04086832246117c1b68a2f0f960fc40fd843901e5028627585c3055902763af86530c6a0ccc3af848108bd01f61a7829510c901de3248647121225c2011c02304c20b4c1c487a50a4a1c4450b84b312d9008e3888023045201dc341826680ef0b4c15540238e220e241b782d70a42023403c8077009201f4011809d156202843f58ab880fb2a9452789c9141602c409d807d19a226240f9409d80462ac405084c7013902864e7861f138102763f5807d147629543f280b101fd008e4db89ef0046284203ccb8d0d3e127a03bc3f5096610a433283f680eb001404c806f07ce0f6429482550f4a01d416986870d0601dc018800905260a3437486bd09fe13dc330821080ef0f9c018836d0d0e13d427e84fb09ca042c05c80f880eb0fcc037c00504aa0b4c04c806f018e13e4221406f800a095429486cb05a602643d282d70d06408c037857f08a61b1c05286490742028c10a8f65007e14840718fc106023e4423a842080df001416b804900d70e842974049950227ec53980a1150d00fe03c8592800b00fc5728005139601dc57680491506008e2638022809300144e5806b007e2b9403b8aed0f2a01bc0248a0c80df01d41c5809c80d70dbc035809d141901ae0028075150601ac01a807715da00fc57289cb06ea2ad40378ac10e4e0f0c0fc8ace813b00144e5803f15ca01dc5768795227e2224416888d10de01d452882d91a6e1df41f18a830a46245c56d8adf013a2ad485b90b9083e449c56b409d80de411c56082db07863f1203aca8314a201ac01a803f15ca01dc5768795000a272c5538255013a0dbc1bb8373141a2ad40aa91cf00ea277c14d913f015a222c319882f11622cfc56f855712150276541807715da2a9c1e4806b006a1ab401f8ae5013a28343168ace813b01ac01a807715da2a9c3568005139600fc572824f0a462b6c4ef8b5c80d700fc572807715da1e5400289cb049e2a0c56789df007202d40f080231116294440888b100d60aec8209073053a2b7c2098ac080471594011406b95da0f240354077813a00fc0598acf007200fc00289df013a01dc410808d03b6358a059c00513962b3c54180b50072277c1f380c4813b00fc5728005139615fc2b98acf13be294456f80b3037202741dc91dc813b00142bf80c9007e01dc52889cb159e02cc410800513be02340ed8cd680ef2b3c03b8a0d176200d401f8ae500ee283400d8aa7013a0dbc1b98ab517220ef452881a515050276553803f000a00e457289df00ee283400d89cb013a) (ReplayFast.packedGroup 6 0x1c243898625134101060008ef11e5e006c7408e2911ca200c415830f006e1bdc1bd403f80023bc4797801b1d0238a4472880310560c3c01b86f706f638a40008ef11e5e006c74088e510021ecc0128f070ebe179c01b86f705160d3c75480a904da19cc34186890c3a106c04485f30e66245201bc03500023bc400d8e81004a3c1c01b85e701ce3b6417b8f2f09ce3cac09084ff1c5223943ff88051fc21f6c16f837516d100de0008027935200d2012c0011de2006c74082b30612009479880270e7e00dc79789a913e615c201bc6871725009e08e80271b72009479880011de2006c740830905660ee44d4865105ae01a45868aa90e8e0d2c1048f2c804f194400d8e81004a3cc410e88010f66176c00086730d0e3cbc4d480890c3a17ec5fc8ea8804b0004778801b1d020c2415983b9053a007c2f38f2f051615c43ff8801101a1ecc0128db9004e401c2d48037007e19cc34186890c3a106c37b86d709fe30b4060403f80363a0415980251b72009c01b80011de20c2400f8f2f0ae21ffc40690070c5e2d1201bc01b1d0200047788309003e3cbc2b88803106e1cfc3ae83d303d23cb2013c02500360e4c1ca8ed901ba0ee414e84f7018100960008ef1004a009c27f802e804f006c74082b300023bc4184801f1e5e15c427b8f2d100a1f6c011801b1d020c242c84025821a03240ea83b90002033a00dc027008e00fc76c801b010203d401380011de2067c79880251d520d3c29a881d10361f0c405807f1a8e2ea40a0402580023bc401f8ed905f2009409a801b006e01048df802f0092012c5fe808b2085012e00d8025008246fc6a38027033e00fc0008f2f135200d4223808b1eea3c82024c01b010227fa01fc01b004e0c8c01f82d1050100fe01383231efe3cbc012801b015e0124714803f1a8e3e248df80f51b7200047788ea900ae01fc3e0836b043245842028f2b073a046c02f8ec08093012c0d7401b804e006c023c9f91c5100fe013832300023bc41f680971e61006e013801b040e3dfa00dc0011de2009c0cf8f31062600dc16c82bd026a3cbc4d48ccb1a8e00bc01a844706fe1a7479088271eea006a012c02700023f2419e802504fe0fec1f183f916f632848e38433135200d44ab89110a5a036a012c27f020e043c0868d471f923cbc0008ef1004e0cf47988081007e38a41188f2b025a26a401784471e420c4c023826b06463b6408c807d1d5201cc7e38227052e01c40128510807f0cec5f94027804e40a46dc4027806e00fc01383291c51009e0008f2f009226a46658d47015a3bc47838027026a061c0c480511d820adc51e89211426418c50c4051806e3022024c0ad1996351c2f58f07006e0cfc71481870b7e111c790865103aa1d5c51e8153056e3b04212826e806f00048148db9006e02140cf90fb067e0024783832b1c520aa40f18ed91d820e5415b8a7717b628f201bc6870d061a2480b8ccb1352002c00480c30069009e186830b1e620cfc714400d89ea042c006922b00b600e46b1400da056003401b84fd0002042c2728e991d363a5473782311bd1003601b84fd00b6247c00084e509ea10341cb810b001a009c74d8e951cde36146f48e9716c6062423f816f1d2214cc254403789ca016c01c84f50216000477e8f4f1eae1a342ed84f5021600dc27e8241080e163439f880311421ad437b8f550bd21a1c90f864a806f48ac27e80010c2a00dc272810b09ea015201bc4fd00b6001c48f800109ca175c02480370482163437e880510061f6c45087c5088e38cc1978dc0806f10f401b84471ded01260248da7090a3c02024c1ab0bae01942238f4480870d2c1a383d7026500fe3158019807e000434380190ca100fe3908bd4805f351c0c48e28804713fc714401f8e2e1a1c08e84270365006e40480039e5e3aa405e8d46800300044b386510002234427b83f300061d4c3d04003803628bc01780010d0e0fcc46884f509ee0cdc001808d05a6098404491d3040a24646648317063a2b2445789bd150e27ec5398a71049612f406a8745071a0e040818035031a29d200dca2f005e000434383f311a213d419b8003011a0b4c130808919920c745648a78800300c400f801b07e6042419b920d1592006c000802f05b20b3416583f307fa0ffc19b920d00460e3c1c581a90e0e29cc07e81d68047006c000802f05b20b3416583f307fa0ffc0848337241a00ac1b788af1aca1c1c1c68389007e03f4246830100f614ea00fc0010036016407780628037000419b802b005e006c2f391ed05b2194402685bf013a30443ae81d5047203241f5854f031626646e6401b8002007c011802f07e60ff41ff800505b2249400d8043153a29cc4e080b50091010e01783f307fa0ffc19b802b08ca0c0402187310d9a3dbc093835b2242082405f835902f214bc0274049953a2a944e0803918062e8454f86571f2a03c45a980fd055d008e017800107e6001419b802b08060b6400d8a9d14e62a944e08039016a3f74601888b153e214c098401b805e00041f98005066e4834015838b071a0e0400d80350942186c74c8f17029a0ae40648dce803f0004328400f806e372a000c00100064834015802f001e00c41b7801f007228144e38acd032222d41c68034803f05cc0038b4c803b085c0b1400f800600ac00086830d120cdc00780990e32)) (q (ReplayFast.packedGroup 6 0x2e0008761022a1f9c523833103c6474a003c47d0f51001600481a3001e0054004800d0346000c0058487004600240d180130002001c3158005001a0814198801b169a0c3c8e2919b1549002e00481a30002008c003862b000a00d40068003176a2b340058975040a096437f40158012068c00780230002001c0028017176a2b340058679049e005200bc02300120004003862b001a068c001848709f22d32009c001022a3bf2008cb910021001e00380128023001c064400b938e001e000802700560004003800b006213e427f8d6300720042003c0070006002c16b8019088213e427f801d002200e43e48f548023005c0188011000e000c01782d7121e0c4454780211231007600b8011000e000c01780311e7a466401c890e8033001c2268002802f00440038031040a00440188007002e006468182e08033002c2748011006239340038003003e3a6c005802f05ae3a5417080f70c56038437b801906d6065c1928e66802f004400f8e9b0016001c001802f05ae0074726802501c218ac27486f70e361c341b58e95002e065c16483651ccd00960088031000e0b8200ec2c5002f001c008803105ae0b84016862a8017005c168800b005e009416b8651004e2a343f3827701d1005e005802f00620b5c328842d00722d2a008c011189d002e627800b002347d4811400b806200bc0408011001628440ec91f513fe005c3af87fc8017020400889ef13f600940e88a0b0016234463e8fec801702044fd82d7001602dc5024011805e1f9c627400797b240ac003891f09fa00c40ee8c1b075600747f6804e800f00c4815802f01020b5c48f800b000e0044014818913f60bac15a80a71d9a111c762402985ae002c0188d65005200e427a8d62805300c468280f51f3e029c68b40118062077416b825d07f63f6c01480950b62054c3aa89a0800f001c0188010805f00bc16b862b00421c6c0b4402f806200344ba402d8a4201b2013c2d702b21942012c2d700090056837842a801f0024005c00f001636142ee8415006600540168027004a3ffc31586f70b35009e0138dd10016361418883171b4a0fcc6d6402d804e00bc0408bd9025600b2017c027011a42ac3da802d9b4a002c6c28dcf12d600b2013c00f082a009c328804d0eba11d2013c027001e002c5198d84804f002c2f380ed23da14ba005c00b001e10547ff8089004e02045d440278016003c20a8fff03020222005c2dd17a2335c00f8dd1004e372c00785e51efa002c8b78bac804f369405d8d77001e17641c186f7006d005600a802f20c2009c0178015067e02ec4b5403781222eb2017cd77000236940c48cd7002a060c268802f041e3692017c015004e021480040158062003c0138d85000236941bb890f0072373466b81890029009e0188026805b003c6e885d9082a00ec18888e7087e201440188011b7e210c45087b3005a46242d885f309d218746bb86731f5a138c2d3873f01d5009e007841519ae009c0008da5031235dc7ff8d851b4a003c2ee801f1ba20c442c68803114213a4016cdd10f8a372a013c00119ae36940c483291aed003e6dc84fb1b72003c8158d84801f37446dc84fd1aee36e427a84e5001e3732012c0011b49008e0048650802b13e46bb4011918600540088cee801300340048687011100260188bf900020034004401b8c3600d2006c4fb0019005627e8003806200b400080231352179c0128ec10c76000c866900b11a63e54004818f02261c72001c02700023bc401680251d8200bc00d87ff1012005415e82c500050056053800122460b6400a87ab0475008e0118034803700b4797801b1d02000477880251d82029c145812904f648247148033007a351a017c0251d82006c740830905ee3c1c1ce8ed8804f008c0168001004e1e143bd87830046009476080a70002006c0c2841b222a16fc179802f14421a4c4718009075200f41a0402f805a006c740828b1b72139c27f84f71e5638a42708f2c804700b4797801b1d02000477880251d820a2c37b8037005e255c2df86990bce19cc13785f30c3a227c4038129004500de00087890d062ef4488402f805a00947608b55005e1e9c89180ab00ba00547c88905011100be01781391e6100be000802d1de2006c74083111e5e009476082c51d5217ec15e86f7051600bc01b803311ce14343ff8803011219cc40488a12362000c3e291891e5500de04c8650805f000477880251d82029c3f380c907d636e2016c02508da3b02012c0251e0e00bc3438037207e0094783802f0d0e00dc018802c806f180c3008971236100b66a380011de2006c740802f003e3cc42c68803114200b437b83110bb6177c34381610e361c3439f858f086a1ac43478f2b0d4a3b62017c0011de2006c7408f2f006e1bdc01f8f310622010471488e5100620ac017804300023bc4797801b1d02010471488e51006228401b86f7051600fc798831101f63cac10c915f1db1010e02180011de23cbc00d8e81008238a44728803105600fc7988311006e1bdc017c34d06fa00c40174043807e0004020801b1de23a0401b86f705163cc41888e2901f6010c795404189d23cac000803f00823bc400d8e811e5e3cc418888e7100622843468c0a8083006c740802d0066351c0868044807f13fc0128f070ebe179c01b803f1db20c9c020834d1676) (ReplayFast.packedGroup 1 0x6000420c8022800700c401180010022003400481a3004600145c983290012039431c800f00060004003800b1722291c19881e51699))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26275 : (runProg 6 (evenMask 217) (s26275,get4 s26275 0) p26275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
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
  intro h20 h36 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z709,(R (R Z4924 u20 20) u84 84),Z709,Z709⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6200,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2621 113),Z7097,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z172,Z3745,Z172,Z172⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5204 u20 20) u84 84) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1935,Z6572,Z1935,Z1935⟩,⟨(R u118 Z2886 118),(R Z7250 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z377 u24 24),Z4064,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1295,(R (R Z5387 u86 86) u102 102),Z1295,Z1295⟩,⟨(R u106 Z2181 106),Z6755,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3094 u44 44),(R Z7672 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z562,Z4400,Z562,Z562⟩,⟨(R u96 Z1421 96),Z5964,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2398 u102 102),Z6907,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),Z4974,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z6272,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2684,Z7124,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1044,(R (R Z5229 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z2025 u104 104),Z6620,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z7287,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1318,(R Z5554 u102 102),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6808,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3117 108),(R Z7734 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z603,Z4674,Z603,Z603⟩,⟨Z1480,Z6016,Z1480,Z1480⟩,⟨(R Z2504 u104 104),Z6959,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z755 79),(R (R Z5059 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1822 36),Z6440,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),(R Z7155 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3863,Z284,Z284⟩,⟨(R Z1153 u24 24),(R (R Z5255 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2045,Z6692,Z2045,Z2045⟩,⟨(R u106 Z2997 106),(R Z7446 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4224 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1335,(R Z5790 u102 102),Z1335,Z1335⟩,⟨Z2329,Z6836,Z2329,Z2329⟩,⟨Z3184,(R Z7781 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4770 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z6076 u104 104),Z1508,Z1508⟩,⟨(R u113 Z2533 113),Z7003,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z5160 u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1893,Z6520,Z1893,Z1893⟩,⟨(R u127 Z2837 127),Z7216,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3982 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z5305 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2135,Z6733,Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z7604,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z506,(R (R Z4280 u86 86) u102 102),Z506,Z506⟩,⟨Z1382,Z5833,Z1382,Z1382⟩,⟨Z2362,(R Z6863 u104 104),Z2362,Z2362⟩,⟨(R u118 Z3223 118),Z7850,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z685,Z4877,Z685,Z685⟩,⟨Z1536,Z6140,Z1536,Z1536⟩,⟨(R u113 Z2569 113),Z7041,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,(R (R Z4931 u20 20) u84 84),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z7104,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3758,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z940 u20 20),(R (R Z5208 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1945 u54 54),Z6580,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7258 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z4092,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1299,(R Z5411 u86 86),Z1299,Z1299⟩,⟨Z2204,Z6760,Z2204,Z2204⟩,⟨(R u108 Z3100 108),Z7693,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨(R u96 Z1427 96),Z5984,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6914,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z737 15),(R Z5028 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1785,Z6308,Z1785,Z1785⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7130 u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R (R Z5233 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2031 36),(R Z6632 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2966,(R Z7355 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5560,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6815,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3140 63),Z7744,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4692,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1491,Z6027,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z762 15),(R (R Z5065 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1830 36),Z6456,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 Z2790 118),Z7169,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3874,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u36 Z2049 36),Z6708,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3004,(R Z7468 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z488,(R (R Z4236 u20 20) u84 84),Z488,Z488⟩,⟨Z1339,(R Z5803 u102 102),Z1339,Z1339⟩,⟨Z2342,Z6845,Z2342,Z2342⟩,⟨(R Z3198 u54 54),(R Z7797 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4780 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z6091,Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z7012,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5167,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6536,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z7224,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3996,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,(R (R Z5309 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6738,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3051 127),Z7631,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4300 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),Z5855,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2369 u42 42),Z6870,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3234 63)⟩,⟨⟨Z691,Z4890,Z691,Z691⟩,⟨Z1545,Z6153,Z1545,Z1545⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7046 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z719,(R (R Z4936 u20 20) u84 84),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7109,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z962,(R (R Z5218 u20 20) u84 84),Z962,Z962⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R Z7265 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4124 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1303,Z5504,Z1303,Z1303⟩,⟨(R u108 Z2217 108),Z6782,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),Z7708,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4468,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1444 u84 84),Z5995,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6933,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z743 79),Z5047,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,Z6336,Z1810,Z1810⟩,⟨(R u49 Z2713 49),(R Z7138 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1075,(R (R Z5241 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u36 Z2036 36),(R Z6644 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2987,Z7422,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4198 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1326,Z5577,Z1326,Z1326⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6821,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7753 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4716,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1495 u95 95),Z6040,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2525 113),Z6989,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,⟨(R u79 Z785 79),(R (R Z5070 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6484,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z7189,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2095,Z6720,Z2095,Z2095⟩,⟨(R u106 Z3008 106),(R Z7571 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4244 u20 20) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1362,(R Z5812 u102 102),Z1362,Z1362⟩,⟨Z2347,Z6850,Z2347,Z2347⟩,⟨(R u118 Z3208 118),(R Z7820 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z669,(R Z4785 u86 86),Z669,Z669⟩,⟨(R Z1522 u32 32),Z6108,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2541,(R Z7021 u104 104),Z2541,Z2541⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z6547,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z7237,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5327 u86 86),Z1287,Z1287⟩,⟨(R u106 Z2171 106),Z6742,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3062 127),(R Z7645 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1397,Z5886,Z1397,Z1397⟩,⟨Z2378,Z6882,Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨Z695,Z4907,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z7064,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z723,(R Z4950 u86 86),Z723,Z723⟩,⟨(R Z1737 u42 42),Z6260,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u36 Z2661 36),Z7117,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z967 u84 84),(R (R Z5222 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,(R Z6604 u104 104),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7275 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5527,Z1307,Z1307⟩,⟨(R u108 Z2225 108),Z6787,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3113 108),(R Z7717 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z599,(R Z4620 u102 102),Z599,Z599⟩,⟨Z1470,(R Z6004 u104 104),Z1470,Z1470⟩,⟨(R Z2476 u44 44),Z6938,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z5053,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z6412,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7144,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨Z1093,(R (R Z5246 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u36 Z2041 36),Z6663,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2991 u42 42),(R Z7437 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z470,(R (R Z4204 u20 20) u84 84),Z470,Z470⟩,⟨Z1330,Z5628,Z1330,Z1330⟩,⟨Z2312,Z6829,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R Z7769 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4751 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z6067,Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R Z6994 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z789 79),(R Z5083 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z6500,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z7198,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5299 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2108 u42 42),Z6725,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R Z7590 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4252 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,Z5825,Z1370,Z1370⟩,⟨Z2352,(R Z6856 u104 104),Z2352,Z2352⟩,⟨(R u118 Z3217 118),(R Z7831 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z678,(R Z4817 u102 102),Z678,Z678⟩,⟨(R u96 Z1529 96),Z6128,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2549 49),Z7033,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3417⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨(R Z887 u20 20),(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,Z6559,Z1928,Z1928⟩,⟨(R (R Z2882 u24 24) u54 54),Z7245,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z360,(R (R Z4054 u20 20) u84 84),Z360,Z360⟩,⟨Z1291,(R Z5339 u86 86),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6749,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3073,Z7657,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4368,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5942,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u106 Z2386 106),Z6897,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z703,Z4920,Z703,Z703⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6188,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2597 49),Z7078,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z711,(R (R Z4925 u20 20) u84 84),Z711,Z711⟩,⟨Z1659,Z6204,Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z7098,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z178,Z3746,Z178,Z178⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5205 u20 20) u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1937,(R Z6575 u104 104),Z1937,Z1937⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7253,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z4068,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1296,(R (R Z5388 u86 86) u102 102),Z1296,Z1296⟩,⟨(R u106 Z2182 106),Z6756,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3095 u44 44),Z7688,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨Z1423,Z5968,Z1423,Z1423⟩,⟨Z2401,Z6909,Z2401,Z2401⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4975,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),Z6280,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2694 u100 100),Z7125,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1046,(R (R Z5230 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z2027 u104 104),Z6627,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z7289,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1319,(R Z5555 u102 102),Z1319,Z1319⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6811 u104 104),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3119,Z7738,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z604 108),Z4676,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1481,Z6019,Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6967,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5060 u20 20) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u36 Z1824 36),Z6448,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2744 113),(R Z7157 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z5256 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2046,Z6699,Z2046,Z2046⟩,⟨(R u106 Z3001 106),Z7450,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4230 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1336,(R Z5791 u102 102),Z1336,Z1336⟩,⟨Z2330,Z6838,Z2330,Z2330⟩,⟨Z3189,Z7784,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4771 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z6085,Z1509,Z1509⟩,⟨(R u113 Z2534 113),Z7005,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z6524,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z7217,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3984 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,(R (R Z5306 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6735,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3045 127),(R Z7612 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R Z4284 u86 86),Z512,Z512⟩,⟨Z1387,Z5834,Z1387,Z1387⟩,⟨Z2363,(R Z6865 u104 104),Z2363,Z2363⟩,Z3226⟩,⟨⟨Z688,Z4879,Z688,Z688⟩,⟨(R u96 Z1538 96),(R Z6143 u104 104),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2570 113),Z7042,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z716,(R (R Z4933 u20 20) u84 84),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7106,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3759,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z941 u20 20),(R (R Z5209 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1946,Z6587,Z1946,Z1946⟩,⟨Z2912,Z7261,Z2912,Z2912⟩⟩,⟨⟨Z390,Z4104,Z390,Z390⟩,⟨Z1300,(R Z5412 u86 86),Z1300,Z1300⟩,⟨(R Z2210 u44 44),Z6761,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3101,Z7694,Z3101,Z3101⟩⟩,⟨⟨(R Z587 u44 44),Z4448,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1432 96),Z5988,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6916,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z739 15),Z5031,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,Z6312,Z1791,Z1791⟩,⟨(R (R Z2698 u84 84) u100 100),Z7133,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R (R Z5234 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2032,(R Z6639 u104 104),Z2032,Z2032⟩,⟨Z2976,Z7358,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4194 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5562,Z1323,Z1323⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6817,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7748 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,Z4694,Z608,Z608⟩,⟨Z1492,Z6028,Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6984,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z763 15),(R (R Z5067 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1831 36),Z6460,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7171,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3875,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2050,Z6713,Z2050,Z2050⟩,⟨(R u106 Z3005 106),(R Z7470 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4238 u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1340,(R Z5807 u102 102),Z1340,Z1340⟩,⟨Z2343,Z6847,Z2343,Z2343⟩,⟨(R Z3199 u54 54),(R Z7799 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4781 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,Z6092,Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R Z7016 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5178,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),Z6540,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z7226,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R (R Z5310 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u106 Z2167 106),Z6739,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3056 127),(R Z7636 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4312 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1392 u95 95),Z5857,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2370 u42 42),Z6871,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3235 63)⟩,⟨⟨Z692,Z4894,Z692,Z692⟩,⟨(R Z1551 u86 86),Z6156,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7049,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z720,(R Z4938 u86 86),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R Z7111 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z964 u84 84),(R (R Z5219 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1978,Z6599,Z1978,Z1978⟩,⟨(R u49 Z2930 49),Z7268,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4128 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1304,(R Z5512 u102 102),Z1304,Z1304⟩,⟨(R u108 Z2218 108),Z6783,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R Z7712 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z593,Z4484,Z593,Z593⟩,⟨Z1447,Z5996,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6934,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z744 79),Z5049,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z6340,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z7139,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z262,Z3848,Z262,Z262⟩,⟨Z1081,(R (R Z5243 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u36 Z2037 36),(R Z6651 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2988 u42 42),(R Z7427 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4199 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨Z2295,(R Z6822 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7755,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,Z4718,Z612,Z612⟩,⟨(R Z1496 u95 95),Z6060,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2526 113),Z6991,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R u79 Z786 79),(R (R Z5071 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6492,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7190,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2104 u42 42),Z6721,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),(R Z7581 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z496,(R (R Z4246 u20 20) u84 84),Z496,Z496⟩,⟨Z1364,(R Z5813 u102 102),Z1364,Z1364⟩,⟨Z2348,Z6852,Z2348,Z2348⟩,⟨(R u118 Z3211 118),(R Z7822 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z671,(R Z4787 u86 86),Z671,Z671⟩,⟨Z1525,Z6112,Z1525,Z1525⟩,⟨(R u49 Z2543 49),Z7023,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z864,(R (R (R Z5194 u20 20) u84 84) u86 86),Z864,Z864⟩,⟨Z1923,Z6548,Z1923,Z1923⟩,⟨Z2859,Z7238,Z2859,Z2859⟩⟩,⟨⟨Z349,Z4036,Z349,Z349⟩,⟨Z1288,(R Z5332 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2172 106),Z6744,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3063 127),Z7649,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4336 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1398,Z5890,Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z6884,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3241 63)⟩,⟨⟨Z696,(R Z4912 u102 102),Z696,Z696⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6168,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2594,Z7069,Z2594,Z2594⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z726 15),(R Z4951 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1758 106),Z6264,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u36 Z2664 36),Z7118,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z969,(R (R Z5223 u20 20) u84 84),Z969,Z969⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R Z7277 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4156 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,Z5528,Z1308,Z1308⟩,⟨Z2235,Z6789,Z2235,Z2235⟩,⟨(R u108 Z3114 108),Z7727,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4632,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1471,Z6007,Z1471,Z1471⟩,⟨(R Z2477 u44 44),(R Z6939 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z750 79),Z5056,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6416,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7148,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u36 Z2042 36),Z6664,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2992,Z7440,Z2992,Z2992⟩⟩,⟨⟨Z471,(R (R Z4206 u20 20) u84 84),Z471,Z471⟩,⟨Z1331,Z5643,Z1331,Z1331⟩,⟨Z2318,Z6830,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7776 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4759 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1505,Z6068,Z1505,Z1505⟩,⟨(R u113 Z2530 113),Z6997,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z5106 u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1873,Z6504,Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z7199,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3918,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1235,(R (R Z5300 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z6727,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),Z7593,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4256 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1371,Z5828,Z1371,Z1371⟩,⟨Z2356,Z6857,Z2356,Z2356⟩,⟨(R u118 Z3218 118),Z7837,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z679,(R Z4868 u102 102),Z679,Z679⟩,⟨(R u96 Z1530 96),Z6131,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2550 49),Z7035,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3737,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z888 u20 20),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1929,Z6560,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u54 54),Z7247,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z366,(R (R Z4056 u20 20) u84 84),Z366,Z366⟩,⟨Z1292,(R (R Z5382 u86 86) u102 102),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6751,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3082,(R Z7667 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),Z4376,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5955,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u106 Z2387 106),Z6904,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z705,(R (R (R Z4921 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6192,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2598 49),Z7081,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z712,(R (R (R Z4928 u20 20) u84 84) u102 102),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6207 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7100 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3749,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z914 u84 84),(R (R (R Z5206 u20 20) u84 84) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1939,(R Z6576 u104 104),Z1939,Z1939⟩,⟨(R u118 Z2896 118),Z7254,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4086 u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1297,(R Z5393 u86 86),Z1297,Z1297⟩,⟨(R u106 Z2187 106),(R Z6757 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3096 u44 44),Z7689,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,Z4408,Z567,Z567⟩,⟨Z1424,Z5972,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6910 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z735 15),Z4978,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1774 36),Z6284,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2695 u84 84),Z7127,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1048,(R (R Z5231 u20 20) u84 84),Z1048,Z1048⟩,⟨(R Z2028 u104 104),Z6628,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z7291,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1320,(R Z5556 u102 102),Z1320,Z1320⟩,⟨(R u108 Z2274 108),Z6812,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z7740,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z605,Z4678,Z605,Z605⟩,⟨Z1482,Z6020,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R Z6975 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z759 15),(R (R Z5061 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),Z6452,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2745 113),Z7160,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1156 88),(R (R Z5257 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u36 Z2047 36),Z6700,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3002,(R Z7454 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4232 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1337,(R Z5792 u102 102),Z1337,Z1337⟩,⟨Z2338,Z6839,Z2338,Z2338⟩,⟨Z3190,Z7786,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4772 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z6087,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z7006,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z6532,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z7218,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z5307 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6736,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3049 127),(R Z7614 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4296 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),Z5853,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,(R Z6866 u104 104),Z2364,Z2364⟩,(R u63 Z3232 63)⟩,⟨⟨Z689,Z4880,Z689,Z689⟩,⟨(R u96 Z1539 96),(R Z6144 u104 104),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2571 113),Z7043,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z717,(R (R Z4934 u20 20) u84 84),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6231,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z7107,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3760,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z960,(R (R (R Z5213 u20 20) u84 84) u102 102),Z960,Z960⟩,⟨(R Z1948 u54 54),Z6588,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2920 49),Z7262,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4108,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1301,(R Z5417 u86 86),Z1301,Z1301⟩,⟨(R Z2212 u44 44),Z6763,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7698 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4452,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1433 96),Z5991,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6917,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z5032,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z6316,Z1808,Z1808⟩,⟨(R (R Z2699 u84 84) u100 100),Z7134,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R Z1072 u86 86),(R (R Z5235 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2034,(R Z6640 u104 104),Z2034,Z2034⟩,⟨Z2978,Z7411,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4196 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,Z5563,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6819,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7750 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4696,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1493,Z6031,Z1493,Z1493⟩,⟨(R u49 Z2518 49),(R Z6985 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z765 15),(R (R Z5068 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1834 36),(R Z6467 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z7181 u104 104),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3878,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2054,Z6714,Z2054,Z2054⟩,⟨Z3006,(R Z7471 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z491,(R (R Z4240 u20 20) u84 84),Z491,Z491⟩,⟨Z1341,(R Z5810 u102 102),Z1341,Z1341⟩,⟨Z2344,Z6848,Z2344,Z2344⟩,⟨Z3200,(R Z7800 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4782 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,Z6099,Z1520,Z1520⟩,⟨(R u113 Z2539 113),(R Z7018 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5186,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z6543 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z7227,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4014 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R (R Z5311 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u106 Z2169 106),Z6740,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3057 127),Z7642,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4316,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1393 u95 95),Z5863,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2373 u42 42),Z6873,(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3236 63)⟩,⟨⟨Z693,Z4898,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z7050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z721,(R Z4947 u86 86),Z721,Z721⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨Z2647,Z7114,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z965 u84 84),(R (R Z5220 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,Z6600,Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z7272 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨Z1305,(R Z5523 u102 102),Z1305,Z1305⟩,⟨(R u108 Z2223 108),Z6784,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3110,(R Z7714 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z594,(R Z4606 u102 102),Z594,Z594⟩,⟨Z1452,Z6000,Z1452,Z1452⟩,⟨Z2454,Z6935,Z2454,Z2454⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z746 79),Z5050,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z6348,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7141,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z263,Z3849,Z263,Z263⟩,⟨Z1082,(R (R Z5244 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2039,(R Z6652 u104 104),Z2039,Z2039⟩,⟨(R Z2989 u42 42),Z7433,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,(R (R Z4200 u20 20) u84 84),Z459,Z459⟩,⟨Z1328,Z5581,Z1328,Z1328⟩,⟨Z2300,Z6826,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7765,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨(R Z1497 u95 95),Z6063,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2527 113),Z6992,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5072 u20 20) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6495,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z7192,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),(R (R Z5288 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2105 u42 42),Z6722,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),Z7585,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4248 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1366,Z5823,Z1366,Z1366⟩,⟨Z2350,Z6853,Z2350,Z2350⟩,⟨(R u118 Z3212 118),(R Z7827 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z676,(R (R Z4790 u86 86) u102 102),Z676,Z676⟩,⟨(R Z1526 u32 32),Z6120,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2544 49),Z7024,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R Z885 u20 20),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,Z6555,Z1925,Z1925⟩,⟨(R Z2880 u54 54),(R Z7241 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,⟨Z1289,(R Z5336 u86 86),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6745,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3068,(R Z7653 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4352,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1404,Z5918,Z1404,Z1404⟩,⟨(R u106 Z2381 106),Z6889,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3242 63)⟩,⟨⟨Z697,Z4916,Z697,Z697⟩,⟨(R u96 Z1644 96),Z6172,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2595 49),Z7070,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z728 15),Z4961,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6267 u104 104),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2669 u20 20),Z7119,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1023,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1023,Z1023⟩,⟨Z2019,Z6616,Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z7279,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1316,(R Z5551 u102 102),Z1316,Z1316⟩,⟨Z2241,Z6790,Z2241,Z2241⟩,⟨Z3115,Z7729,Z3115,Z3115⟩⟩,⟨⟨(R u108 Z601 108),Z4634,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1478,Z6008,Z1478,Z1478⟩,⟨Z2478,Z6942,Z2478,Z2478⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),Z6420,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2738 113),(R Z7152 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨Z1129,(R (R Z5253 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u36 Z2043 36),Z6671,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u106 Z2994 106),Z7441,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4208 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1332,Z5683,Z1332,Z1332⟩,⟨Z2319,(R Z6832 u104 104),Z2319,Z2319⟩,⟨Z3175,(R Z7778 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z6072,Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z6998,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5110,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1879,(R Z6507 u104 104),Z1879,Z1879⟩,⟨(R u63 Z2826 63),Z7201,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3976,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1236,(R (R Z5303 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u106 Z2115 106),Z6728,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),Z7594,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4260 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1375,Z5830,Z1375,Z1375⟩,⟨Z2357,Z6860,Z2357,Z2357⟩,⟨(R u118 Z3220 118),Z7839,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z682,(R Z4872 u102 102),Z682,Z682⟩,⟨Z1532,Z6132,Z1532,Z1532⟩,⟨(R u49 Z2551 49),Z7038,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3739,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z889,(R (R (R Z5202 u20 20) u84 84) u86 86),Z889,Z889⟩,⟨Z1931,Z6567,Z1931,Z1931⟩,⟨(R Z2884 u24 24),Z7248,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z375,(R Z4058 u86 86),Z375,Z375⟩,⟨Z1293,(R (R Z5384 u86 86) u102 102),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6753,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3086,(R Z7669 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4388 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),Z5956,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2390,Z6905,Z2390,Z2390⟩,(R u127 Z3249 127)⟩,⟨⟨Z706,(R (R Z4922 u20 20) u84 84),Z706,Z706⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6195,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2607 49),Z7095,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z714,(R (R Z4929 u20 20) u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6208 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z7103,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3756,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z915 u86 86),(R (R (R Z5207 u20 20) u84 84) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1942,Z6579,Z1942,Z1942⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7256,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4088 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1298,(R Z5408 u86 86),Z1298,Z1298⟩,⟨Z2189,Z6758,Z2189,Z2189⟩,⟨(R Z3097 u44 44),(R Z7690 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z576,Z4412,Z576,Z576⟩,⟨(R u96 Z1426 96),Z5980,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6913,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨(R u15 Z736 15),(R Z5024 u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1783,Z6292,Z1783,Z1783⟩,⟨(R (R Z2696 u84 84) u100 100),Z7128,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,(R (R Z5232 u20 20) u84 84),Z1065,Z1065⟩,⟨Z2029,(R Z6631 u104 104),Z2029,Z2029⟩,⟨Z2965,Z7349,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z5558 u102 102),Z1321,Z1321⟩,⟨(R u108 Z2278 108),Z6814,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3128 63),(R Z7741 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4680,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1490,Z6025,Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6981,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),Z6455,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 Z2781 118),Z7167,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3873,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2048 36),Z6707,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u106 Z3003 106),Z7458,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z486,(R (R Z4234 u20 20) u84 84),Z486,Z486⟩,⟨Z1338,(R Z5802 u102 102),Z1338,Z1338⟩,⟨Z2341,(R Z6841 u104 104),Z2341,Z2341⟩,⟨Z3196,Z7795,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z6088,Z1517,Z1517⟩,⟨(R u113 Z2536 113),(R Z7009 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z6535,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z7220 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3988 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5308 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6737,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3050 127),(R Z7617 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4298 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),Z5854,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2368,(R Z6868 u104 104),Z2368,Z2368⟩,(R u63 Z3233 63)⟩,⟨⟨Z690,Z4889,Z690,Z690⟩,⟨(R u96 Z1542 96),Z6148,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7044,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z718,(R (R Z4935 u20 20) u84 84),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6232,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7108,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3761,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z961,(R (R Z5214 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1950 u54 54),Z6591,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2921 49),Z7264,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4122 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1302,(R Z5422 u102 102),Z1302,Z1302⟩,⟨(R Z2214 u44 44),Z6778,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z7702,Z3106,Z3106⟩⟩,⟨⟨(R Z589 u44 44),Z4456,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1439 96),Z5992,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6928,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z5035,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z6323 u104 104),Z1809,Z1809⟩,⟨Z2700,Z7136,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3842,Z251,Z251⟩,⟨(R Z1074 u86 86),(R (R (R Z5238 u20 20) u84 84) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2035 36),(R Z6643 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2986 u42 42),(R Z7416 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4197 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1325,Z5573,Z1325,Z1325⟩,⟨(R u108 Z2287 108),Z6820,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),(R Z7751 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4712,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1494 u95 95),Z6032,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2524 49),Z6988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u15 Z767 15),(R (R Z5069 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1837 36),Z6483,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z7184,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R Z1181 u95 95),(R (R (R Z5282 u20 20) u84 84) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨(R u106 Z3007 106),Z7476,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4242 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1343,(R Z5811 u102 102),Z1343,Z1343⟩,⟨Z2345,(R Z6849 u104 104),Z2345,Z2345⟩,⟨(R Z3201 u54 54),(R Z7819 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4783 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1521 u32 32),Z6104,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2540 113),(R Z7019 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5188,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6544 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7231 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4016 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,(R (R Z5312 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u106 Z2170 106),(R Z6741 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),Z7643,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4320,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,Z5864,Z1394,Z1394⟩,⟨(R u106 Z2375 106),Z6880,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3237 63)⟩,⟨⟨Z694,(R (R Z4904 u20 20) u84 84),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6160,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z7052,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z722,(R Z4948 u86 86),Z722,Z722⟩,⟨(R u36 Z1725 36),Z6256,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2655 36),Z7115,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z207 1),Z3765,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z966 u84 84),(R (R Z5221 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2002,(R Z6603 u104 104),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z7274 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1306,Z5524,Z1306,Z1306⟩,⟨(R u108 Z2224 108),(R Z6786 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),(R Z7715 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4608 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1453,(R Z6003 u104 104),Z1453,Z1453⟩,⟨(R Z2475 u44 44),Z6936,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z5052,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z6408,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7142,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1084,(R (R Z5245 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2040,Z6660,Z2040,Z2040⟩,⟨(R Z2990 u42 42),Z7434,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z460,(R (R Z4202 u20 20) u84 84),Z460,Z460⟩,⟨Z1329,Z5583,Z1329,Z1329⟩,⟨Z2302,Z6828,Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z7767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4734 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),Z6064,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2528 113),Z6993,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),(R Z5074 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6496,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2806,(R Z7195 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5289 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2107 u42 42),(R Z6724 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,Z7587,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4250 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5824,Z1369,Z1369⟩,⟨Z2351,Z6855,Z2351,Z2351⟩,⟨(R u118 Z3214 118),(R Z7829 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z677,(R Z4795 u86 86),Z677,Z677⟩,⟨(R u96 Z1527 96),Z6124,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2545 49),Z7031,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3733,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z886 u20 20),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1926,Z6556,Z1926,Z1926⟩,⟨(R (R Z2881 u24 24) u54 54),Z7244,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z357,Z4052,Z357,Z357⟩,⟨Z1290,(R Z5337 u86 86),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6747,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3071,Z7654,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4356,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,Z5938,Z1410,Z1410⟩,⟨Z2384,(R Z6894 u104 104),Z2384,Z2384⟩,(R u63 Z3244 63)⟩,⟨⟨Z702,Z4917,Z702,Z702⟩,⟨(R u96 Z1645 96),Z6184,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2596 49),(R Z7075 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z730 15),(R Z4970 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R Z6268 u104 104),Z1765,Z1765⟩,⟨Z2678,(R Z7121 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R (R Z5227 u20 20) u84 84),Z1025,Z1025⟩,⟨(R Z2024 u104 104),Z6619,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z7280,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4169,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1317,(R Z5553 u102 102),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6792,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3116 108),Z7731,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z602,Z4636,Z602,Z602⟩,⟨Z1479,Z6015,Z1479,Z1479⟩,⟨(R Z2479 u44 44),Z6943,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z753 79),(R (R Z5058 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1821 36),Z6436,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),(R Z7154 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3862,Z275,Z275⟩,⟨Z1141,(R (R Z5254 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2044,Z6691,Z2044,Z2044⟩,⟨Z2995,Z7444,Z2995,Z2995⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1334,Z5699,Z1334,Z1334⟩,⟨Z2326,Z6835,Z2326,Z2326⟩,⟨Z3177,(R Z7779 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4769 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z6075 u104 104),Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z7002 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z793 79),Z5111,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1880,Z6512,Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z7215,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z5304 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u106 Z2116 106),Z6731,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),Z7596,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4268 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1376,Z5832,Z1376,Z1376⟩,⟨Z2358,Z6862,Z2358,Z2358⟩,⟨(R u118 Z3221 118),Z7841,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z683,(R Z4873 u102 102),Z683,Z683⟩,⟨Z1533,Z6136,Z1533,Z1533⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7040,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3432⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5203 u20 20) u84 84) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1933,Z6568,Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u54 54),Z7249,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4060 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1294,(R (R Z5386 u86 86) u102 102),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6754,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3092 u44 44),(R Z7670 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4392,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5960,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u106 Z2393 106),Z6906,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z708,(R (R Z4923 u20 20) u84 84),Z708,Z708⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6196,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2610 49),Z7096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26275 ok26275)
