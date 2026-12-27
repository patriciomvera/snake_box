import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s26672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756688303235072024) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 1004410478438940684) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 8707836055084459556872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 990899682509815876) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 837761893560320040) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 12819300400) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 747678905225494548) (lf 133605092909203) (lf 133605092909203)) (lf 16846250203)) (node (node (lf 86321931657349) (lf 136354475016236) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 909835982755938374) (lf 136901614297241) (lf 136901614297241)) (node (lf 8191345281055680184474) (lf 7231889380094826070054) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326217)) (node (node (lf 14698373275) (lf 138555109785678) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 6124985639985762959368) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 882803388063301680) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 1135002773809905688) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 1062954524816015372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513037) (lf 6272640659568023879692) (lf 15906513037) (lf 15906513037)) (node (lf 111225898279995991999184944) (lf 7453367414664683094076) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537246853) (lf 8855301938875533361192) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688749) (lf 129755190755376) (lf 62125695688749) (lf 62125695688749)) (node (lf 761945) (lf 846758097833033748) (lf 761945) (lf 761945)) (lf 1153060608667254972)) (node (node (lf 12282175639) (lf 8855401021365870575662) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393259) (lf 972888576562495562) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 7231970444888118886438) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 103914386137229) (lf 860264503768612872) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027664488512300269574) (lf 7969741112153366380552) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 197919140266024) (lf 882808885621522480) (lf 197919140266024) (lf 197919140266024)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 783712100156801052) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 1004417076045676564) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 846753699786522636) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126035163082014898) (lf 8560226106682844512324) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3288457225) (lf 819750793317302316) (lf 3288457225) (lf 3288457225)) (node (lf 7583834161) (lf 118760075100248) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 882806691967041556) (lf 135804116164807) (lf 135804116164807)) (lf 2056415)) (node (node (lf 101715094462613) (lf 138555109589046) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 1062972121565462608) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537184) (lf 8560262118987189125158) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3359023)) (node (node (lf 778255) (lf 891787499385962504) (lf 778255) (lf 778255)) (node (lf 14027382921) (lf 828760197098258440) (lf 14027382921) (lf 14027382921)) (node (lf 1925227) (lf 1062957271447273520) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 1677795333) (lf 1116994972638724124) (lf 1677795333) (lf 1677795333)) (node (lf 102816082649227) (lf 860290894061338662) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096337) (lf 7674692288364302270476) (lf 7584096337) (lf 7584096337)) (node (lf 141303956185305) (lf 8707908153360427843666) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 981890277923356716) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 936856487451033668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384921) (lf 7748515297854340235284) (lf 14564384921) (lf 14564384921)) (lf 17249018081)) (node (node (lf 7969822190145161560200) (lf 1117015865775882304) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581247) (lf 1044956066809110620) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1062950678538584106) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 1062972116733624328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044949476048404616) (lf 7969840191345168711688) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 200118633341034) (lf 1062950679075455026) (lf 200118633341034) (lf 200118633341034)) (lf 136352327270435)))) (node (node (node (node (lf 90119) (lf 864774695634173976) (lf 90119) (lf 90119)) (node (lf 352291) (lf 909832137485139980) (lf 352291) (lf 352291)) (node (lf 14027415693) (lf 666609713886167052) (lf 14027415693) (lf 14027415693)) (node (lf 16040943823) (lf 972888582535184458) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 981877083783659560) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 107764957872176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089988771729391762) (lf 7748380189865518874644) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067180253)) (node (node (lf 83572884127876) (lf 16913465388) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614182553) (lf 1004418178912763974) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 101166210220070) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 8855446079352376918102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 7231790284410349322248) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1044932977064558640) (lf 15638257863) (lf 15638257863)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 8265069170114444247064) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 1004393986301149204) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611341) (lf 7969741114352389636108) (lf 15906611341) (lf 15906611341)) (node (lf 111225898279994892218925104) (lf 8560172059089269456956) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 385039) (lf 8855364989270316662824) (lf 385039) (lf 385039)) (node (lf 4362477615) (lf 860290894866645042) (lf 4362477615) (lf 4362477615)) (node (lf 761925) (lf 936830091722620948) (lf 761925) (lf 761925)) (lf 1056863)) (node (node (lf 12282159239) (lf 1135026964542472238) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1062960575552520266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 8707709970787567370278) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 1004384089891045384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503843527) (lf 8707628889501600137224) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 945859281344233520) (lf 136904835915945) (lf 136904835915945)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 927827290380140572) (lf 10134560903) (lf 10134560903)) (node (lf 12416524455) (lf 1004421474092253204) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 990868890009862156) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 8560235113882099269700) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219405) (lf 1080959575597105196) (lf 5436219405) (lf 5436219405)) (node (lf 133603213631667) (lf 129755191378028) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 945857086750343188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023615)) (node (node (lf 101715631349909) (lf 1117024661466382394) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472891) (lf 990907373118521426) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474265) (lf 801734195516145706) (lf 141302345474265) (lf 141302345474265)) (lf 3359035)) (node (node (lf 1319055) (lf 936853734980976648) (lf 1319055) (lf 1319055)) (node (lf 14564335813) (lf 882806691161735176) (lf 14564335813) (lf 14564335813)) (node (lf 7181262891) (lf 990906273405468720) (lf 7181262891) (lf 7181262891)) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 8855301932278463594524) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654538793098) (lf 105014769352746) (lf 128654538793098) (lf 128654538793098)) (node (lf 16174948559) (lf 7674728317161321299980) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315186360) (lf 8707908158857985982556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013756563) (lf 138551350525996) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 945863680263340100) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930329) (lf 8707745989688981749780) (lf 136904298930329) (lf 136904298930329)) (lf 17248821441)) (node (node (lf 6107144219) (lf 8043744299713359953998) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 5460866824533992112136) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8707709972986590625834) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 4362346525) (lf 860278797688422412) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 8707746006181656166450) (lf 139104396091627) (lf 139104396091627)) (lf 138552290164803)))) (node (node (node (node (lf 1204357) (lf 1008889885857513496) (lf 1204357) (lf 1204357)) (node (lf 1867944) (lf 936825694683004940) (lf 1867944) (lf 1867944)) (node (lf 15906611403) (lf 7231790286609372577804) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 972892980581695570) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 138549739749416) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 122608834625584) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973368901) (lf 765693303735009300) (lf 5973368901) (lf 5973368901)) (lf 141304224653501)) (node (node (lf 1677910035) (lf 8855274920576303972398) (lf 1677910035) (lf 1677910035)) (node (lf 1116994424628641944) (lf 1062958376529264710) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321693) (lf 972868784883105830) (lf 6510321693) (lf 6510321693)) (lf 3490065)) (node (node (lf 103914386186389) (lf 138555109851222) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 8559955857719852957704) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 108863999754288) (lf 16577781959) (lf 16577781959)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 1117015863091527704) (lf 10000375941) (lf 10000375941)) (node (lf 819750800968704134) (lf 122607895740436) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970472298791052) (lf 828755799320117260) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1153054011731837136) (lf 8117513251714218213436) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892706443) (lf 1117010366607048744) (lf 13892706443) (lf 13892706443)) (node (lf 3288703017) (lf 1004418177570586674) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151174) (lf 1044916484390125588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 115457138689183988937637950)) (node (node (lf 1253401) (lf 1117024660661076014) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1004418179583852624) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7969876236634862157862) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 122604673695752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393151111) (lf 882780298319101960) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016101) (lf 1062952873400696880) (lf 16712016101) (lf 16712016101)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 1080949679992438812) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1044957719029415956) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 8560090967907697573900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880247) (lf 8707854102468317904964) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090457404407816) (lf 963870381587218476) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 133053122240658) (lf 972882535489667132) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973401625) (lf 1062950677062189076) (lf 5973401625) (lf 5973401625)) (lf 8657969249)) (node (node (lf 119309428007061) (lf 1135020368680566848) (lf 119309428007061) (lf 119309428007061)) (node (lf 138551351550138) (lf 1062964968028889170) (lf 138551351550138) (lf 138551351550138)) (node (lf 9445746397716005191888) (lf 972870983906361386) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 1269903) (lf 1004418174752014344) (lf 1269903) (lf 1269903)) (node (lf 14564237449) (lf 945857085945036808) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 1044950569250865200) (lf 15906726059) (lf 15906726059)) (lf 3219847))) (node (node (node (lf 10268778629) (lf 8855364982673246896156) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 1004410480452206634) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843409) (lf 7748569336651822268428) (lf 1843409) (lf 1843409)) (lf 1153058409375531192)) (node (node (lf 1220629) (lf 136353266909228) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 990899676537126980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 8707800032884510294036) (lf 51133398278219) (lf 51133398278219)) (lf 3219847)) (node (node (lf 10537361555) (lf 8265123242996786741326) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288176160) (lf 828739306377019400) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906709733) (lf 8707746001783609655338) (lf 15906709733) (lf 15906709733)) (lf 3293511)) (node (node (lf 6509830169) (lf 76972189679628) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 8707745983091911983112) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 945859288189517884) (lf 16175177957) (lf 16175177957)) (lf 16913465379)))) (node (node (node (node (lf 1204363) (lf 7084333434206809341976) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1004421473555382284) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 7969660049559096819724) (lf 15906513093) (lf 15906513093)) (node (lf 62129722695729) (lf 1062968271664152664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946263557) (lf 1116988376374165544) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176664227982) (lf 114355585286192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 680005) (lf 8560054943508725055508) (lf 680005) (lf 680005)) (lf 1153060609606910140)) (node (node (lf 3691175955) (lf 1135012670891098158) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 936859779543466058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 882806693175001126) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 103914654638229) (lf 1117024664016519264) (lf 103914654638229) (lf 103914654638229)) (node (lf 1876165) (lf 828753600028393480) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 118759604551728) (lf 1908841) (lf 1908841)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 6862945485923151052828) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1004411578487455764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523139655) (lf 8560054939110678544396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 8707908141265799938108) (lf 16577880243) (lf 16577880243))) (node (node (lf 927837190347636870) (lf 1117015864165269544) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703085) (lf 107764488331332) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 7748434233061047418900) (lf 119311441748167) (lf 119311441748167)) (lf 2105567)) (node (node (lf 84628054144109948558278664) (lf 1116998272918487094) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094124077) (lf 1044949475577888848) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 8707800042780114944038) (lf 1827023) (lf 1827023)) (lf 3309863)) (node (node (lf 778273) (lf 882810539452432392) (lf 778273) (lf 778273)) (node (lf 15637995717) (lf 972852292208689160) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803241) (lf 945863679390810160) (lf 136905372803241) (lf 136905372803241)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 8855220867485170778140) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 91265840840742) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 972878683977744396) (lf 1712209) (lf 1712209)) (node (lf 9150697582724241866934) (lf 8117540285406610391122) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 1080966172666970156) (lf 3422724115) (lf 3422724115)) (node (lf 417813) (lf 1004411581708681284) (lf 417813) (lf 417813)) (node (lf 15101272279) (lf 7969840197942238478356) (lf 15101272279) (lf 15101272279)) (lf 17249050865)) (node (node (lf 7969714099905612644488) (lf 8855419045659984740416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532543) (lf 1004423677678944344) (lf 532543) (lf 532543)) (node (lf 9445746397715736690848) (lf 882806693443436586) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3473729)) (node (node (lf 1564823) (lf 1044940126038065160) (lf 1564823) (lf 1564823)) (node (lf 15638077577) (lf 1062950676256882696) (lf 15638077577) (lf 15638077577)) (node (lf 16846250155) (lf 1062968266563715120) (lf 16846250155) (lf 16846250155)) (lf 83565836787736))) (node (node (node (lf 1138699) (lf 1135039057962598428) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 1044940128319766570) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 8707800028486463782924) (lf 1728595) (lf 1728595)) (lf 16980599003)) (node (node (lf 1677893637) (lf 1080983764853276716) (lf 1677893637) (lf 1677893637)) (node (lf 106115288719513) (lf 1044957722250641476) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961242) (lf 8560262109091584475156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3318163)) (node (node (lf 12550627475) (lf 1117015866715406414) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728417) (lf 7969624018563054534664) (lf 141300197728417) (lf 141300197728417)) (node (lf 1941733) (lf 8560262121186212380714) (lf 1941733) (lf 1941733)) (lf 3260747)) (node (node (lf 10805813401) (lf 860290892316508172) (lf 10805813401) (lf 10805813401)) (node (lf 13893197963) (lf 8707800026287440527368) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1062952878501363772) (lf 1957999) (lf 1957999)) (lf 7084252369413516525592))))) (node (node (node (node (node (lf 90117) (lf 8855193843688383250456) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 891817738975625228) (lf 15101075617) (lf 15101075617)) (node (lf 14027415749) (lf 8560280116893024223240) (lf 14027415749) (lf 14027415749)) (node (lf 16175194343) (lf 1044942878038360132) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 864783491727196200) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 14966784048) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 828753600833699860) (lf 133605361344659) (lf 133605361344659)) (lf 16846250171)) (node (node (lf 702645114753925252) (lf 138553498271788) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288604825) (lf 936857586962661446) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956933029675162) (lf 7969759143044550311974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178765)) (node (node (lf 1286173) (lf 8265123247394833252438) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 666607514862911496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 909824986230177840) (lf 6912794663) (lf 6912794663)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 8855301930079440338968) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 1062926485121916940) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611397) (lf 747674507178983436) (lf 15906611397) (lf 15906611397)) (node (lf 111225344864161882050265136) (lf 7674728343549600366652) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85771370446980) (lf 1116998271978962984) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622121) (lf 129749620613168) (lf 35737416622121) (lf 35737416622121)) (node (lf 729157) (lf 882786895388868628) (lf 729157) (lf 729157)) (lf 1056891)) (node (node (lf 14429659287) (lf 1117010367009701934) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 990902975072010314) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 7453331373773036159014) (lf 139103322218653) (lf 139103322218653)) (lf 3391773)) (node (node (lf 121506572181645) (lf 630578720997998600) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 8707610875103090622472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 197919610052648) (lf 891816085010481200) (lf 197919610052648) (lf 197919610052648)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 819740897712635932) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 945837291984273428) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 882782497342357516) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 8707800059272789360708) (lf 2023543) (lf 2023543))) (node (node (lf 5435940873) (lf 837765192095219756) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 122610043519064) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 891813891221798932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056383)) (node (node (lf 119307280507029) (lf 8855301948771138011194) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738221912093) (lf 972892981051457618) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 8707836071577133973542) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 909832137216704520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638143175) (lf 8560090965708674318344) (lf 15638143175) (lf 15638143175)) (node (lf 8255283307) (lf 1044946171204288560) (lf 8255283307) (lf 8255283307)) (lf 3457393))) (node (node (node (lf 2751537157) (lf 1135009371148206108) (lf 2751537157) (lf 2751537157)) (node (lf 129205167055019) (lf 1004410480183771174) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 8117414146134136815628) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303956054201) (lf 8560280160873489334360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 1008911876090232876) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 936856481008582724) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043033) (lf 7969876226739257507860) (lf 136903762043033) (lf 136903762043033)) (lf 17249018049)) (node (node (lf 1269787) (lf 1117024661869035584) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1062970465587028060) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 7231970447087142141994) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 1318945) (lf 860268902083624972) (lf 1318945) (lf 1318945)) (node (lf 1044953874094915720) (lf 8117414143935113560072) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1639371844329750572) (lf 7231970451485188653106) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 136352327295040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927825091356885016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 909804096918732812) (lf 417827) (lf 417827)) (node (lf 14832722117) (lf 6567707499954620760076) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 972891881070067792) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1008898681950535720) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 107758515421232) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 7969741118750436147220) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139105067180221)) (node (node (lf 85771907383428) (lf 8264961095818015064110) (lf 85771907383428) (lf 85771907383428)) (node (lf 864792845495894168) (lf 972886377539240006) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321755) (lf 846767993437683750) (lf 6510321755) (lf 6510321755)) (lf 3375377)) (node (node (lf 85837127663780156267462668) (lf 1117015867252277334) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 7748299118475156291592) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1062947375842476080) (lf 15638257831) (lf 15638257831)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 8855364980474223640600) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 1004396185324437524) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472298791108) (lf 8560036924712169029644) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9445818464107210014928) (lf 8707746011679214305340) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 647183) (lf 1117005968560472104) (lf 647183) (lf 647183)) (node (lf 62126769446959) (lf 882810542271004722) (lf 62126769446959) (lf 62126769446959)) (node (lf 761877) (lf 945837291111579668) (lf 761877) (lf 761877)) (lf 1007735)) (node (node (lf 14429642887) (lf 8855446057362144362542) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1062960569982378058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 7453367402570055188518) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 860278797419986952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 801715503818473480) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 972880879511109680) (lf 15638257833) (lf 15638257833)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 963856087935975452) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 990873288258060308) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 1044912086343614476) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 8117540277710028996676) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604681) (lf 136351119163436) (lf 3288604681) (lf 3288604681)) (node (lf 133603213598867) (lf 129757338861676) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 972878684514615316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958111)) (node (node (lf 119307817394325) (lf 8265069192104676802624) (lf 119307817394325) (lf 119307817394325)) (node (lf 139100906021021) (lf 1004423677276291154) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890961569) (lf 101166478655530) (lf 123709890961569) (lf 123709890961569)) (lf 3440955)) (node (node (lf 1564833) (lf 936823495659749384) (lf 1564833) (lf 1564833)) (node (lf 15638077637) (lf 891813890416492552) (lf 15638077637) (lf 15638077637)) (node (lf 16040960235) (lf 1044949469739221040) (lf 16040960235) (lf 16040960235)) (lf 3252619))) (node (node (node (lf 10268778631) (lf 1116998271173656604) (lf 10268778631) (lf 10268778631)) (node (lf 128655344099466) (lf 122606955397162) (lf 128655344099466) (lf 128655344099466)) (node (lf 15101206735) (lf 7748515293456293724172) (lf 15101206735) (lf 15101206735)) (lf 1153058410315055288)) (node (node (lf 14161240211) (lf 963883575726948396) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1004418178778546244) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 8707754996888236507156) (lf 16711884953) (lf 16711884953)) (lf 9482761497348356702400)) (node (node (lf 3959644179) (lf 8265105228598277226574) (lf 3959644179) (lf 3959644179)) (node (lf 11806208975238779502624) (lf 6124949611188743929864) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990891) (lf 7453367404769078444074) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 6509830173) (lf 860280996711710732) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 7748515291257270468616) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 8707908135768241799218) (lf 16175177963) (lf 16175177963)) (lf 1080981565829988387)))) (node (node (node (node (lf 1597573) (lf 1080947480969183256) (lf 1597573) (lf 1597573)) (node (lf 15302197380) (lf 945832893937762316) (lf 15302197380) (lf 15302197380)) (node (lf 14832722061) (lf 7305577262904345001996) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 990907379091210322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 7084333443002902364200) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 111063492804656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 729171) (lf 828755799856988180) (lf 729171) (lf 729171)) (lf 141304224522429)) (node (node (lf 1677910023) (lf 1116994973846683694) (lf 1677910023) (lf 1677910023)) (node (lf 9150449853405433495704) (lf 1062958370959122502) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101305051) (lf 8117369124431514189862) (lf 15101305051) (lf 15101305051)) (lf 3522833)) (node (node (lf 121506572230805) (lf 1117015867520712794) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 8707529810309797806088) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 111063023042608) (lf 16577781927) (lf 16577781927)) (lf 3277145))) (node (node (node (lf 1155205) (lf 1117024659184680984) (lf 1155205) (lf 1155205)) (node (lf 1035927981531660455) (lf 882810540257738772) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062970471896088716) (lf 6936741460621285212172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1153054011731804368) (lf 8560235109484052758588) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222791) (lf 8265123222106065813544) (lf 11745222791) (lf 11745222791)) (node (lf 62125695672361) (lf 972882534818578482) (lf 62125695672361) (lf 62125695672361)) (node (lf 103366625961301253300994070) (lf 1062930883168043028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2105595)) (node (node (lf 48929945346069) (lf 1135039059170557998) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575931) (lf 972891875097378896) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 8560172046994641551398) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 105015709597704) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 891787497708060680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 891820483057057840) (lf 136904835899561) (lf 136904835899561)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 136349911187484) (lf 11208417415) (lf 11208417415)) (node (lf 12416524425) (lf 1062930883168428052) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297806) (lf 846777894411141132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 8707908145663846449220) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389090458612383756) (lf 1080963973643681836) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 133053390676114) (lf 1044940129527726140) (lf 133053390676114) (lf 133053390676114)) (node (lf 53332287348761) (lf 7231970434992514236436) (lf 53332287348761) (lf 53332287348761)) (lf 8657969217)) (node (node (lf 119309428072601) (lf 8855401031261475225664) (lf 119309428072601) (lf 119309428072601)) (node (lf 1135012671898730652) (lf 1062972121699680338) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8302034753247350751392) (lf 1044928579018031146) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375425)) (node (node (lf 1564827) (lf 972852292678778888) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 972878683709308936) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 1062964968028782640) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 11342520453) (lf 1117010365801742364) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416811) (lf 1004418177033715754) (lf 59926672416811) (lf 59926672416811)) (node (lf 1974481) (lf 7969930265536739541004) (lf 1974481) (lf 1974481)) (lf 8255135803)) (node (node (lf 1677893651) (lf 1008923970718318636) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651826838) (lf 1004423676336767044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072629275) (lf 7969939277134040809492) (lf 67626072629275) (lf 67626072629275)) (lf 3227907)) (node (node (lf 10537361547) (lf 1117012568180473934) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705503264) (lf 6936606350433440595976) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241477) (lf 8560226092389193351210) (lf 15638241477) (lf 15638241477)) (lf 3162443)) (node (node (lf 532513) (lf 122604942131212) (lf 532513) (lf 532513)) (node (lf 99740291233317385788735498) (lf 7969930263337716285448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 972880885953790012) (lf 16980517101) (lf 16980517101)) (lf 16913465411)))) (node (node (node (node (lf 873778601320824964) (lf 8264925054926368129048) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 30239724216359) (lf 990868890211549196) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366541) (lf 8117234002149041668108) (lf 14027366541) (lf 14027366541)) (node (lf 70926084186161) (lf 1044956072177893468) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3020136461) (lf 8855256902879259574312) (lf 3020136461) (lf 3020136461)) (node (lf 26941189365801) (lf 122609505796144) (lf 26941189365801) (lf 26941189365801)) (node (lf 5570600981) (lf 8707628896098669903892) (lf 5570600981) (lf 5570600981)) (lf 1153060609606779068)) (node (node (lf 5838921751) (lf 8265069182209072152622) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 1004417079669555274) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 972878685722574886) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 121506840682645) (lf 1135039062526001248) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613957) (lf 6936723444023752441864) (lf 1613957) (lf 1613957)) (node (lf 62129454243881) (lf 120958627840048) (lf 62129454243881) (lf 62129454243881)) (lf 3318163))) (node (node (node (lf 1613957) (lf 8264898035527627112476) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 909808494965243924) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 8707628891700623392780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 7453376426261984362564) (lf 16846315731) (lf 16846315731))) (node (node (lf 1006739465) (lf 1117024660258422824) (lf 1006739465) (lf 1006739465)) (node (lf 4362477609) (lf 122608701341764) (lf 4362477609) (lf 4362477609)) (node (lf 119311441748119) (lf 8117369114535909539860) (lf 119311441748119) (lf 119311441748119)) (lf 2105535)) (node (node (lf 10330573015638421454868) (lf 8265105215404137693238) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4094124061) (lf 1044949469739343952) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 7969939287029645459494) (lf 1843297) (lf 1843297)) (lf 3424553)) (node (node (lf 221207) (lf 882780300131205128) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 990866690986606600) (lf 13356277897) (lf 13356277897)) (node (lf 16175145129) (lf 972885277557686320) (lf 16175145129) (lf 16175145129)) (lf 3195245))) (node (node (node (lf 1122313) (lf 1116988375568859164) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 122606686961702) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 990893082487259148) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905775456473) (lf 8560262143176444936274) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570207763) (lf 136351924568108) (lf 5570207763) (lf 5570207763)) (node (lf 499733) (lf 909834889686761540) (lf 499733) (lf 499733)) (node (lf 136904298930391) (lf 8117414150532183326740) (lf 136904298930391) (lf 136904298930391)) (lf 17249050849)) (node (node (lf 7969822190145161576596) (lf 1117012567240949824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516155) (lf 1044953867785855064) (lf 516155) (lf 516155)) (node (lf 876647) (lf 936849888971980842) (lf 876647) (lf 876647)) (lf 3506497)) (node (node (lf 1826967) (lf 1044909887320743944) (lf 1826967) (lf 1826967)) (node (lf 15638143113) (lf 7231970428395444469768) (lf 15638143113) (lf 15638143113)) (node (lf 15772246187) (lf 1062977062656868400) (lf 15772246187) (lf 15772246187)) (lf 83567380365336))) (node (node (node (lf 2885787659) (lf 138555109376028) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350157) (lf 1062954526829281322) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 8560262104693537964044) (lf 6107619411) (lf 6107619411)) (lf 16980598971)) (node (node (lf 204821) (lf 136354072313900) (lf 204821) (lf 204821)) (node (lf 136902151184567) (lf 1062957277017636932) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 8707836061681529323540) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 14698111123) (lf 1135030265224888398) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 8117197971152999383048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876165) (lf 8707908131370195288106) (lf 1876165) (lf 1876165)) (lf 3293515)) (node (node (lf 12953329821) (lf 1004406080392364044) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 8117513223126915891208) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 936856486981271620) (lf 7584211023) (lf 7584211023)) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 286725) (lf 1116985076765491224) (lf 286725) (lf 286725)) (node (lf 1008911880453062808) (lf 891789698409218060) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14832771275) (lf 8707908112678497615880) (lf 14832771275) (lf 14832771275)) (node (lf 16175194319) (lf 1062957276547874884) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 927833887449907240) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 105015977410608) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089990970954113218) (lf 6936723450620822208532) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846119099)) (node (node (lf 702645114753925252) (lf 136355548889132) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184553) (lf 936857580520210502) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029609626) (lf 8707628905994274553894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195149)) (node (node (lf 85835946946058649289785356) (lf 1117012568717344854) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 828743704423596040) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 936846584397054000) (lf 16040927463) (lf 16040927463)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 1116998270905221144) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 1062972117002059788) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832672909) (lf 6936723446222775697420) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991998988336) (lf 7748515319844572790844) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 122891) (lf 1135012670488444968) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 129757338239024) (lf 3288719401) (lf 3288719401)) (node (lf 5973254165) (lf 891794094777827348) (lf 5973254165) (lf 5973254165)) (lf 1056887)) (node (node (lf 12282159251) (lf 1135024765519183918) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 1044946177043005514) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 7674692302657953431590) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 121508719730837) (lf 860268901815189512) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504384708614) (lf 828755799051681800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 909830483788398640) (lf 132506789404841) (lf 132506789404841)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 837755296490553372) (lf 4765048839) (lf 4765048839)) (node (lf 1333091880732508168) (lf 972882532805312532) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912858300559) (lf 945832893065068556) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 7969939303522319876164) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288440841) (lf 864786790262095916) (lf 3288440841) (lf 3288440841)) (node (lf 3959873587) (lf 122610311954524) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 909828289731313684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023663)) (node (node (lf 119309428007063) (lf 1116998273186922554) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 972892974609006674) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471083827036192) (lf 8707854085975643488294) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3424567)) (node (node (lf 1319067) (lf 909801897895477256) (lf 1319067) (lf 1319067)) (node (lf 14564253833) (lf 8707664918298619166728) (lf 14564253833) (lf 14564253833)) (node (lf 7315742795) (lf 945870276460675120) (lf 7315742795) (lf 7315742795)) (lf 3482023))) (node (node (node (lf 2751668233) (lf 7600923335263932383260) (lf 2751668233) (lf 2751668233)) (node (lf 102266259726474) (lf 1044957720237375526) (lf 102266259726474) (lf 102266259726474)) (node (lf 1712335) (lf 8560136003903971360780) (lf 1712335) (lf 1712335)) (node (lf 136904835801273) (lf 8707854113463434182744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 1080969471201902636) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1004417079266902084) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 8117450179329202356244) (lf 16711950553) (lf 16711950553)) (lf 17248952545)) (node (node (lf 1946378259) (lf 1135039060378517568) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 1062977068226936936) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 7674692304856976687146) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 2214830105) (lf 666609717040283660) (lf 2214830105) (lf 2214830105)) (node (lf 1044953874766020744) (lf 8560136001704948105224) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 200118431989804) (lf 7674692309255023198258) (lf 200118431989804) (lf 200118431989804)) (lf 1008919579315667022)))) (node (node (node (node (lf 1106053) (lf 963853888912719896) (lf 1106053) (lf 1106053)) (node (lf 15369314437) (lf 1004413776973873164) (lf 15369314437) (lf 15369314437)) (node (lf 15906463941) (lf 828743704692031500) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 1044949475108126800) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 1080956277062205480) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 122608700391472) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 8560036929110215540756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067049149)) (node (node (lf 85772108734596) (lf 1116992774823395374) (lf 85772108734596) (lf 85772108734596)) (node (lf 1116998273120780456) (lf 990900776048754758) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 882796790993518630) (lf 53332555816989) (lf 53332555816989)) (lf 3408145)) (node (node (lf 85837127663781805736230924) (lf 1135030265761759318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 7969660047360073564168) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 103366441533488) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1117010365533306904) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 122605479002132) (lf 100617059360903) (lf 100617059360903)) (node (lf 990906280788394124) (lf 8707610877302113878028) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1153054011731837160) (lf 8560226102284798001212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 8265105207707556298792) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 1004410480989077554) (lf 7583703087) (lf 7583703087)) (node (lf 565269) (lf 972858889278455828) (lf 565269) (lf 565269)) (lf 1007727)) (node (node (lf 14429905047) (lf 1117015864567922734) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1062972121162809418) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 7674728331454972461094) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 860280996443275272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503909063) (lf 101164196954120) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 990895278289027120) (lf 16175145189) (lf 16175145189)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 981870486713892892) (lf 13355786375) (lf 13355786375)) (node (lf 15637749927) (lf 1004423673115541524) (lf 15637749927) (lf 15637749927)) (node (lf 131405532684431) (lf 1062926485121531916) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130743) (lf 8560262135479863541828) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219401) (lf 138550142418988) (lf 5436219401) (lf 5436219401)) (node (lf 102266796662930) (lf 882810542942093372) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777753) (lf 990893083024130068) (lf 1777753) (lf 1777753)) (lf 1958079)) (node (node (lf 101715094446217) (lf 8855365002464456196160) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472861) (lf 1044950569250971730) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 846770192460939306) (lf 141302345474209) (lf 141302345474209)) (lf 3506491)) (node (node (lf 1826977) (lf 1004417075240370184) (lf 1826977) (lf 1826977)) (node (lf 14027366537) (lf 909828288926007304) (lf 14027366537) (lf 14027366537)) (node (lf 16846266603) (lf 972892974139195440) (lf 16846266603) (lf 16846266603)) (lf 3449251))) (node (node (node (lf 11342520455) (lf 1135012669683138588) (lf 11342520455) (lf 11342520455)) (node (lf 1053944579064422538) (lf 882810541734133802) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948559) (lf 8560172032700990390284) (lf 16174948559) (lf 16174948559)) (lf 1121531562716496056)) (node (node (lf 14161436819) (lf 1008919572671741996) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 972885278027612228) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570648) (lf 7969930269934786052116) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162371)) (node (node (lf 6107127827) (lf 8855401038958056620110) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601584) (lf 6272523563778688778248) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990851) (lf 7674728333653995716650) (lf 1990851) (lf 1990851)) (lf 3227975)) (node (node (lf 270361) (lf 1004396184787566604) (lf 270361) (lf 270361)) (node (lf 12175256455500754599946) (lf 8117450172732132589576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 882808893406216252) (lf 16980484331) (lf 16980484331)) (lf 138552827101219)))) (node (node (node (node (lf 1138823) (lf 136349642752024) (lf 1138823) (lf 1138823)) (node (lf 15302197380) (lf 1004418175020449804) (lf 15302197380) (lf 15302197380)) (node (lf 15906463885) (lf 7674512144379207122956) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 990910677626093656) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 8264925063722461151272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 122609103093808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241804357) (lf 6936741465019331723284) (lf 6241804357) (lf 6241804357)) (lf 139104127525053)) (node (node (lf 3691192343) (lf 8855301942174068244526) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120665752) (lf 1062972120894373958) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 139103322218715) (lf 8707664934791293583398) (lf 139103322218715) (lf 139103322218715)) (lf 3375385)) (node (node (lf 103914386186381) (lf 1135039062123348058) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 747672308155727880) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 114361557975088) (lf 15503777959) (lf 15503777959)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 138555109343256) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487942) (lf 882786897200971796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062970472298741900) (lf 7231889365801174908940) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1153054011597586640) (lf 8560280145480326545468) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13892706439) (lf 1117012565630337064) (lf 13892706439) (lf 13892706439)) (node (lf 4362477613) (lf 105015978426428) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 7231925398996240449556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105591)) (node (node (lf 48929945329673) (lf 138555109523502) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026797) (lf 990906273606893648) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 8707745999584586399782) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 270363) (lf 122607895642120) (lf 270363) (lf 270363)) (node (lf 14027382981) (lf 909801896485978120) (lf 14027382981) (lf 14027382981)) (node (lf 15638241449) (lf 909834881834975280) (lf 15638241449) (lf 15638241449)) (lf 3228009))) (node (node (node (lf 13355901063) (lf 138548934443036) (lf 13355901063) (lf 13355901063)) (node (lf 15637881001) (lf 1062972117538930708) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125265038) (lf 882806691430170636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781943) (lf 8560262142076933308496) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389090458612383752) (lf 136351656099884) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 1089973376620322962) (lf 891820491177246788) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510288921) (lf 7305757411287486660628) (lf 6510288921) (lf 6510288921)) (lf 8657838145)) (node (node (lf 119309428007049) (lf 1117010368217661504) (lf 119309428007049) (lf 119309428007049)) (node (lf 138551150198940) (lf 990910678095855704) (lf 138551150198940) (lf 138551150198940)) (node (lf 9445746397716005191840) (lf 1062942977795948586) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408193)) (node (node (lf 1826971) (lf 990866691188293640) (lf 1826971) (lf 1826971)) (node (lf 15638143185) (lf 990893082218823688) (lf 15638143185) (lf 15638143185)) (node (lf 16040943787) (lf 990910671452045360) (lf 16040943787) (lf 16040943787)) (lf 3359103))) (node (node (node (lf 11342651529) (lf 8855446047466539712540) (lf 11342651529) (lf 11342651529)) (node (lf 33538124898317) (lf 990885382885965866) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079633) (lf 8117504218126684389388) (lf 16175079633) (lf 16175079633)) (lf 16980599027)) (node (node (lf 1946361877) (lf 1080981565829988396) (lf 1946361877) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 1044942878508122180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 8117513229723985657876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3252619)) (node (node (lf 12550643867) (lf 1135026966689955918) (lf 12550643867) (lf 12550643867)) (node (lf 106115557171361) (lf 7231754255613330292744) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908965) (lf 8707800044979138199594) (lf 1908965) (lf 1908965)) (lf 3195211)) (node (node (lf 794657) (lf 105015709630476) (lf 794657) (lf 794657)) (node (lf 14698537163) (lf 8117504215927661133832) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 990895284463304764) (lf 16980484325) (lf 16980484325)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1089541) (lf 8855220865286147522584) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 1044940126306500620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611409) (lf 8559955859918876213260) (lf 15906611409) (lf 15906611409)) (node (lf 62129722499121) (lf 1062970470687408220) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652997285959254020) (lf 8855274917277769089064) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 118753631862832) (lf 35737416622125) (lf 35737416622125)) (node (lf 679957) (lf 801722100888240148) (lf 679957) (lf 679957)) (lf 9445872513899808129212)) (node (node (lf 10268893331) (lf 1117005968963125294) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 945866978798223434) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 1044936279760633894) (lf 139103053766813) (lf 139103053766813)) (lf 3490073)) (node (node (lf 103914654638221) (lf 138555109933152) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 7231871349203642138632) (lf 1630279) (lf 1630279)) (node (lf 197919610052710) (lf 127555697705008) (lf 197919610052710) (lf 197919610052710)) (lf 3375457))) (node (node (node (lf 1105927) (lf 8855193845887406506012) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1004413777510744084) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 801717702841729036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7674755369545411149892) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288457229) (lf 1135039058767904808) (lf 3288457229) (lf 3288457229)) (node (lf 62126769446953) (lf 108864470450246) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 8707664924895688933396) (lf 135804250415303) (lf 135804250415303)) (lf 2056439)) (node (node (lf 10330573015638421454856) (lf 8265123229802647207990) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 33539064438813) (lf 1062963874087403600) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800657) (lf 8560235097389424853030) (lf 53332555800657) (lf 53332555800657)) (lf 3162411)) (node (node (lf 221199) (lf 1004410478170505224) (lf 221199) (lf 221199)) (node (lf 14564335815) (lf 1044909887320358920) (lf 14564335815) (lf 14564335815)) (node (lf 16712016041) (lf 990899676335603760) (lf 16712016041) (lf 16712016041)) (lf 3244397))) (node (node (node (lf 1677795335) (lf 1135002774078341148) (lf 1677795335) (lf 1677795335)) (node (lf 90068884478223274941366282) (lf 860285396503117862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223439) (lf 1062950676525318156) (lf 6510223439) (lf 6510223439)) (node (lf 136905775456441) (lf 8707836095766389784658) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 138550947823660) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 909834883244310596) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 8560136008302017871892) (lf 123709622509721) (lf 123709622509721)) (lf 17249050817)) (node (node (lf 7969822186296669536392) (lf 1135026965750431808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516151) (lf 1062968266563772504) (lf 516151) (lf 516151)) (node (lf 1594332549051072546) (lf 972878685991010346) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 3522881)) (node (node (lf 1564815) (lf 1062954524547579912) (lf 1564815) (lf 1564815)) (node (lf 1044953874766020804) (lf 7674692286165279014920) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1941613) (lf 846777896961278002) (lf 1941613) (lf 1941613)) (lf 85764860043292))) (node (node (node (lf 5033271307) (lf 783718697226567720) (lf 5033271307) (lf 5033271307)) (node (lf 59927477755949) (lf 1062972119015325738) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605361377491) (lf 8707836057283482812428) (lf 133605361377491) (lf 133605361377491)) (lf 16846315739)) (node (node (lf 237589) (lf 138553095569452) (lf 237589) (lf 237589)) (node (lf 101717107875993) (lf 1062957271447494724) (lf 101717107875993) (lf 101717107875993)) (node (lf 138003542139091) (lf 8707908119275567382548) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 12550627467) (lf 1117024662808559694) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151800) (lf 8559919828922833928200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 101167015542832) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 15100813469) (lf 882810539720867852) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 8560235080896750436360) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 945863686236028996) (lf 7584210991) (lf 7584210991)) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 548869) (lf 783709901133545496) (lf 548869) (lf 548869)) (node (lf 319523) (lf 1004411577950584844) (lf 319523) (lf 319523)) (node (lf 15906513099) (lf 6124985642184786214924) (lf 15906513099) (lf 15906513099)) (node (lf 16175194287) (lf 972886383511928902) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 963862685005742120) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 122608163455024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 981902380672499858) (lf 7231871355800711905300) (lf 981902380672499858) (lf 981902380672499858)) (lf 9298289549712696230074)) (node (node (lf 85772108734610) (lf 138554572144684) (lf 85772108734610) (lf 85772108734610)) (node (lf 136902151184537) (lf 1004417079401119814) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956382669815962) (lf 801731996492890150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 1135026967226826838) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 6936642379230459625480) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 972875381952888880) (lf 16577798375) (lf 16577798375)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 1135012669414703128) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 860278798225293332) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906414733) (lf 7674593209172499939340) (lf 15906414733) (lf 15906414733)) (node (lf 111225898279995991730552880) (lf 8117450201319434911804) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 122887) (lf 8265069178910537269288) (lf 122887) (lf 122887)) (node (lf 62125695688745) (lf 122607895986226) (lf 62125695688745) (lf 62125695688745)) (node (lf 729109) (lf 909808493555744788) (lf 729109) (lf 729109)) (lf 1056879)) (node (node (lf 14429642899) (lf 8265123225404600696878) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1044946171204460618) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 7748479278952925855782) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3473693)) (node (node (lf 121508719730829) (lf 666607518017028104) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430101703) (lf 6936741458422261956616) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 936852081955274800) (lf 16712016103) (lf 16712016103)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 864776894657429532) (lf 9597689991) (lf 9597689991)) (node (lf 1333122667527872550) (lf 972858889748545556) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 131405666967751) (lf 972854491231944716) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130803) (lf 8117513256112264724548) (lf 16712130803) (lf 16712130803))) (node (node (lf 5435924489) (lf 1008901980485435436) (lf 5435924489) (lf 5435924489)) (node (lf 3691405331) (lf 127556168122472) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 936849887495585812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023647)) (node (node (lf 88520954912905) (lf 1135012671696404538) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557187741) (lf 1004421478253002834) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890961617) (lf 8707908129171172032550) (lf 123709890961617) (lf 123709890961617)) (lf 3506487)) (node (node (lf 1319063) (lf 1004413776705437704) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 846777894142705672) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 972891874627551280) (lf 7315742763) (lf 7315742763)) (lf 3506545))) (node (node (node (lf 9740061028098481635332) (lf 8265006121918684200988) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128655344124075) (lf 1062972118746890278) (lf 128655344124075) (lf 128655344124075)) (node (lf 15101206735) (lf 8707709956493916209164) (lf 15101206735) (lf 15101206735)) (node (lf 1153058410315186392) (lf 8707908156658962727000) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161207443) (lf 136352327270444) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 945863686705791044) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272217) (lf 8560172037099036901396) (lf 15101272217) (lf 15101272217)) (lf 17248952513)) (node (node (lf 3959660571) (lf 138555109670976) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1062977062656868447) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 8560136020396645777450) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 270365) (lf 1004384090159480844) (lf 270365) (lf 270365)) (node (lf 1044953874766004360) (lf 8707709954294892953608) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 200118633340972) (lf 8117414167024857743410) (lf 200118633340972) (lf 200118633340972)) (lf 1080977167783411747)))) (node (node (node (node (lf 1138821) (lf 981868287690637336) (lf 1138821) (lf 1138821)) (node (lf 1376388) (lf 936853735249412108) (lf 1376388) (lf 1376388)) (node (lf 13624713357) (lf 6936642381429482881036) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 1062963873617641552) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 136350716493864) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 108864469516336) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853523) (lf 8707610881700160389140) (lf 6241853523) (lf 6241853523)) (lf 141304224653533)) (node (node (lf 1237015) (lf 7084387489496965791790) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 1044943972181205062) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869853) (lf 945847186716229670) (lf 6241869853) (lf 6241869853)) (lf 3457297)) (node (node (lf 86322065875085) (lf 1117024663345430614) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 8117233999950018412552) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 107764488110128) (lf 16040911015) (lf 16040911015)) (lf 3408215))) (node (node (node (lf 1122437) (lf 8855446045267516456984) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 105015709696020) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963874826322060) (lf 765688905688498188) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1085498367919587536) (lf 8707800054874742849596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745222795) (lf 8855401018067335692328) (lf 11745222795) (lf 11745222795)) (node (lf 35737416605737) (lf 936846585403932722) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106587207) (lf 990873288056373268) (lf 48934106587207) (lf 48934106587207)) (lf 909407)) (node (node (lf 7896026202252887867526) (lf 1135030263077404718) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 945870277333106768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 7748515307749944885286) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 8117414157133615939724) (lf 105012487651336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430036103) (lf 846751500763267080) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1044938474622779440) (lf 132506789388457) (lf 132506789388457)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 1008892084880769052) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 1044916484390510612) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297862) (lf 828760197366693900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880279) (lf 8560280149878373056580) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473235529736) (lf 864791188308672556) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 133053390700723) (lf 936852082962071612) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510288983) (lf 1044936278552674324) (lf 6510288983) (lf 6510288983)) (lf 9445859000902036996286)) (node (node (lf 119307280490633) (lf 1117005970171084864) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565801365660) (lf 1044957723190165586) (lf 105565801365660) (lf 105565801365660)) (node (lf 141302345441489) (lf 882798990016774186) (lf 141302345441489) (lf 141302345441489)) (lf 3522875)) (node (node (lf 1269911) (lf 945830694914506760) (lf 1269911) (lf 1269911)) (node (lf 15638143173) (lf 936849886690279432) (lf 15638143173) (lf 15638143173)) (node (lf 15906726091) (lf 990907372917112880) (lf 15906726091) (lf 15906726091)) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 8265069172313467502620) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350187) (lf 882798991828877354) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353743) (lf 8707745985290935238668) (lf 132506252353743) (lf 132506252353743)) (lf 9445854497302006923448)) (node (node (lf 7748434236364146507923) (lf 1080977167783411756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1004421477313478724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 8560226080294565445652) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 6107389979) (lf 1117010369157185614) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 630578717843881992) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1089999768121016514) (lf 8560172049193664806954) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260743)) (node (node (lf 4362346521) (lf 105012756086796) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 8560172030501967134728) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 936852088934760508) (lf 139104396091621) (lf 139104396091621)) (lf 138553095569443)))) (node (node (node (node (lf 1204359) (lf 138548666007576) (lf 1204359) (lf 1204359)) (node (lf 1867908) (lf 972854491702034444) (lf 1867908) (lf 1867908)) (node (lf 14832771269) (lf 7748299120674179547148) (lf 14832771269) (lf 14832771269)) (node (lf 62129722695761) (lf 1044953873154637912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 8855220874082240544808) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 114362027737136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761939) (lf 7969759133148945661972) (lf 761939) (lf 761939)) (lf 1153060609606910172)) (node (node (lf 5838675991) (lf 1116998272381616174) (lf 5838675991) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 936859785985917002) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890977949) (lf 846777896155971622) (lf 123709890977949) (lf 123709890977949)) (lf 3408153)) (node (node (lf 88521223348365) (lf 138555109883994) (lf 88521223348365) (lf 88521223348365)) (node (lf 178125514752004) (lf 6567788562548890320904) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076870068535266164902) (lf 115461069619248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835))) (node (node (node (lf 1220741) (lf 756690502258327580) (lf 1220741) (lf 1220741)) (node (lf 1035927981128999046) (lf 1004410478975811604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1695823) (lf 7969759128750899150860) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707854098070271393852) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 8855446054063609479208) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446957) (lf 107764958822468) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215052822) (lf 7674647256766074994708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105583)) (node (node (lf 10330320810210796666888) (lf 8855301946572114755638) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 1004423677142073424) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 8560226090190170095654) (lf 1827031) (lf 1827031)) (lf 3227943)) (node (node (lf 270351) (lf 860290892048072712) (lf 270351) (lf 270351)) (node (lf 14564253893) (lf 945830694041813000) (lf 14564253893) (lf 14564253893)) (node (lf 16712081641) (lf 936856480001851440) (lf 16712081641) (lf 16712081641)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 8264925057125391384604) (lf 13356032135) (lf 13356032135)) (node (lf 15637749897) (lf 105014500917286) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092016033906830) (lf 936849886958714892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 8707836094666878156880) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389090458612367368) (lf 864793387331960876) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 499763) (lf 891820484734795844) (lf 499763) (lf 499763)) (node (lf 1549291054346977304) (lf 7674692292762348781588) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 17249050873)) (node (node (lf 6789122479188201341064) (lf 1135024766727143488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551351550108) (lf 990910671653404760) (lf 138551351550108) (lf 138551351550108)) (node (lf 9445746397716005126304) (lf 846777896424407082) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 1237135) (lf 1004423672310235144) (lf 1237135) (lf 1237135)) (node (lf 14564335753) (lf 1044936277747367944) (lf 14564335753) (lf 14564335753)) (node (lf 16846250187) (lf 1044953867785797680) (lf 16846250187) (lf 16846250187)) (lf 3383707))) (node (node (node (lf 756688309476966532) (lf 1117024659453116444) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723179) (lf 1004423674591936554) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079633) (lf 8560226075896518934540) (lf 16175079633) (lf 16175079633)) (lf 16980599019)) (node (node (lf 1946361877) (lf 136353803845676) (lf 1946361877) (lf 1946361877)) (node (lf 106115288719529) (lf 1044942872669577284) (lf 106115288719529) (lf 106115288719529)) (node (lf 104575551798932480008470554) (lf 8117540251321749930004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3293443)) (node (node (lf 14698127515) (lf 8855446074954330406990) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728441) (lf 7674476113383164837896) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 7969939289228668715050) (lf 15906676933) (lf 15906676933)) (lf 3244363)) (node (node (lf 6510092321) (lf 122607895674892) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 8560226073697495678984) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 1044938479991849020) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 702645107706527768)))) (node (node (node (node (lf 872488965) (lf 1116988375300423704) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1044912086343999500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832771213) (lf 8707529812508821061644) (lf 14832771213) (lf 14832771213)) (node (lf 62129454063665) (lf 1062977067757174888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246859) (lf 1116994973444030504) (lf 10537246859) (lf 10537246859)) (node (lf 3288719405) (lf 127556167467056) (lf 3288719405) (lf 3288719405)) (node (lf 6241853509) (lf 101165002260500) (lf 6241853509) (lf 6241853509)) (lf 1139548160517701820)) (node (node (lf 10268893319) (lf 8265105211006091182126) (lf 10268893319) (lf 10268893319)) (node (lf 103916399583387) (lf 1004418179181199434) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1062950678270148646) (lf 16980386013) (lf 16980386013)) (lf 3522841)) (node (node (lf 121508719763613) (lf 138555110064240) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736550504854511682) (lf 7748380183268449107976) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551800360) (lf 129754720993328) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 1116985077033926684) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128487) (lf 936830092729516052) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 101164465389580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 7969930296323065118788) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435940877) (lf 138555109474344) (lf 5435940877) (lf 5435940877)) (node (lf 7583703081) (lf 122609640865874) (lf 7583703081) (lf 7583703081)) (node (lf 119311441649815) (lf 846777894948012052) (lf 119311441649815) (lf 119311441649815)) (lf 2056431)) (node (node (lf 84122774184073) (lf 1117024661197946934) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 1062963868517261392) (lf 4362575917) (lf 4362575917)) (node (lf 106389051217826615441096736) (lf 8707809049979369701414) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3309867)) (node (node (lf 188431) (lf 891817738707189768) (lf 188431) (lf 188431)) (node (lf 15638077639) (lf 1062924286098276360) (lf 15638077639) (lf 15638077639)) (node (lf 9150666052579048063144) (lf 1044942872669356080) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342701))) (node (node (node (lf 2751537159) (lf 8855274910680699322396) (lf 2751537159) (lf 2751537159)) (node (lf 90068884532266470469812234) (lf 105015709843494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965263) (lf 7231970430594467725324) (lf 7583965263) (lf 7583965263)) (node (lf 136905775325369) (lf 8560280157574954451026) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 927847081589604396) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1004413780731969604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885015) (lf 8707709960891962720276) (lf 16711885015) (lf 16711885015)) (lf 17249018097)) (node (node (lf 7969822190145161576584) (lf 8855446067257749012544) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516143) (lf 1062972122102333528) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 990893084500525098) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 1826959) (lf 1062924286098661384) (lf 1826959) (lf 1826959)) (node (lf 972891882010476680) (lf 7748479262460251439112) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129722712109) (lf 936849889508851762) (lf 62129722712109) (lf 62129722712109)) (lf 85766403620892))) (node (node (node (lf 2885902347) (lf 819747494782402600) (lf 2885902347) (lf 2885902347)) (node (lf 59926672416781) (lf 105015306240048) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410953375891) (lf 8707908114877520871436) (lf 120410953375891) (lf 120410953375891)) (lf 16846315707)) (node (node (lf 86321931657363) (lf 1080987063388209196) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297257) (lf 1062972120760156228) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 6936741474914936373286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293449)) (node (node (lf 14698111115) (lf 1135039061318041678) (lf 14698111115) (lf 14698111115)) (node (lf 9445602264933595545760) (lf 8707493781512778776584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 846774590507466800) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 12953329817) (lf 882782499154460684) (lf 12953329817) (lf 12953329817)) (node (lf 129207314768011) (lf 8560262102494514708488) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 972885284000301124) (lf 7449731119) (lf 7449731119)) (lf 1116978479695626264))))))
set_option maxRecDepth 524288 in
private def p26672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbe1b2812105dd218629581eb0a221502244c6b50d7a1a5a19ec63f09110cd619e886b10c20cd44294f6d8a6e194c1d684c8891303b42444f6b8a1e14444c9444187c60f9c22083b29ed314ac36a85411dea0dc227bc16908f613da7b3c3910bb615ba19ec33d11ce0cdc46d4f658a66139c10086db0aa90cae1b1832a9ec707140e781569ec300bc02580769ebf139c10085549ebb07340ed81569eb7038c2454f59805a041400b80769eaf012c11b4f558a6a14dc2424f538b26163c3674f5183f2055a7a7c2ad122d0cf619e834312893d361c980e309113d2e33d832a9e93171c10482770f793d1e36e837e9e8b0e4c2444f4380ce1bfe3db879b0dfd3d062c582329e7f02a4144432d86c60cb279ec3630cf60cb279dc175035d31362ed809304d50a661b3829898670d840fd837a985f30bc61d8c3304e6319a61dce6d04de30ea617cc2f188209dc6264d6984f635a279cc2950c1f183c305856e8ab311dc3728558888f0f9c1f1844707653cde1f38e8707c521ce439809b11ed1ffe3ff809b10293cd662c813518190e0e37483829e67092417882389e633cc45d680c7187d3cc606480cd16e13cbe64f8bad026a3662796c03702052efe5d18bbf047e3012795cd0d048236fa3b3c79b0ecd3ca60e281cf02bd00ee2bd803a9e4f00cc1074bfb8066085a01dc03b04252fb65fd849917d93a362ca8e8c9e4b03f40c34f2386c21ba4101837e9e431b7434e4f1f8dd2080c1c04f1d8bfa0d7c15680a9050d3c6e1a686dd07013c6629586d108c2150a1cbc385072d3c5e77f86d70d9d058637481609e2b020412e4f13806e08520b0c533040615620aec15d038e0582788c0ed09190b7e1ae82de8deb1bd43b14f0f8aea084a778c3591de13c3601183969e170e3c02880b707653c262ba8f078066084a3a0c7d70e813c163cf87238fa61c8a781c1ff1e03048c0af4eff8cee19d42b74efd86c21b8c17d83829df70d841c14ef98bfa0a9c31344538a7202dc2294ef78a5607dc77885431deb1d6c3d2c7a70f493bc60fb83729dbb00c475d801a9daf04840ff82f902bd3b56339816f063138461018382836718fc07682d0836306c40e281b28f7b157477885e48dfb160c02283a48deb1f4437e4147828e15d470b46ef80ae0f8a0a3c14717a615ec6ff8e110dde38241c485791c320e5c3b286f50f7a17146cc8e158c321782338c67b0d9d19b633886b50cd938460118edc9abb1b6434b46ef8dde3b723b9c78d0fae1c52377c4ad095212646658e151c22038c37747358ed21d82377c5650ac6126476a41479dae1cd42bd8dff070a051c3b087650dde1bd43d587730f7a382404980891aba316410485c704f215742f1857f0c2e381c1e08e0a828f0e141cb802718b202140a347738b8a1cd42bd8dff070a01e400c85650ac61dcc1f884ef091615ec775ceeb1bfd3bce2ae8ef18f721f3c3d54eef8c32178a776c617158317142f147358e6a1594017801b0af637fc5608ccb01c63bae24c8e109dd300bc1074ac38c32167a560c57b095a37fa39ac7350092011c0068ac1158615ec6ff8027005231646658df38146063c0cb81e08e7b0c7c0f047358e7a35740258d1b0af637fc0268e070afe0e1c01e800d072e1d843778735040e15841348283043e08ec107473d8af637fc2bc8e190b8e013470383870e7a37cc13b8ee7872e3b962f28edf8eca3b6e3e587bc8e7b012c68d857b1bfe15e470c85c7009a381c10383871dbe3b9462c807b072e1d84377873d1db60972772c049008e00345608ac31dc20784771c19501453b860ce80a29dbf09cc6cc4edd8af637fa76dc2851b313b6632b812d05e13b5e2bc8e189dab384427d848a9da71dcc3e787609da32f4c0628d989d9f106c62c4147870a12b46658019001e2b0456183970952009c0118e1518b22f4c0d18083020a04fe0a3813f03c13b3631e868505a53b2e32b812d098d11a623486050c613b260e481c705321b141794ec78c0e0a62762c6790a0504362ba8210820f043400881069d87021c0514ec18a66156231ac053046d18be31786b70c693afe6fc82491a513af634183289d77037c06e81e09d7309241074eb78b023abc75ac5a11d5b3ab439a44538c22114a14bc367052d1a8629c861108ad1a7e34f86b30d413a8600380031d413ace29c84528ee31e6c3b84eb18f9e1dca3b4c6ef0ed13abe00280010b02087a756c7cf0f613aae3e7873c9d531dac3ba4ea782460782752c5c70b8a35aa751c00700021ece2bf83a28de31bc43d9476b8de21daa750c5c507dd3a7e2f28e9d8ee61f3c3dc477b8aea15ec2bc8e5285270d9c14946f98df21dea74dc7cf0e693a662c085a09d2f038c0854e958f461c3e3e2870e9d27049c095801a824b04a4092801a823b047c08e801a87030d841c04e918cf205dc2814e8f8c6215c43194e8d80ae08da745c34703f60e021b8c35906e13a2607082d09ad309fc1388d68905b1354267882c9d0f11941d94e858c3e187470f4e83838e073c0d74e8183f204840af4e7f9bde0b5c6ef4e7d839207440d74e7b8ad20b2411c4e798d761acc0ba832a9cef39dc30e86171b5d39de6d8861f1c7139d673a8d8b0c3e37aa73ac61d0c2e3622739c6bb0d7239c6027805303c139be018810a9cdb0a0413e8277185d15b62b6806d00e6006a735c1f706dd) (q (ReplayFast.packedGroup 6 0x5d479e50158bfa02a43ce87a30e821c3c3d58f1d202a034a80fc7090f7d407632786cea03717fc21d46398c721b3a80cc1fb0dce0e0280bc5ff050d405613c8624a02700dc10b50118d6e0a62807c75b0f4a15127c4c6dd1f113be63d187ab0e1e1e743a082bf015217f477c87c304820352806c6e50aad402e2e882669d4f14dc75350098dca3dc2803c6e70c6540162dd8f98a007040407f801a88d31b64234500189ba3c027ffc6db08e2148a382c6f10e093ff60bb8fca9f5b3eb43124ffb8a8a3e4c09e4ff985260a64305826a9e2b147c36d8f149fef3a542a24ff583ae055a7f9c71d02793fc6056843c9fdf1a142834fed8c0e3fae2dd86329fd307fc1818efa9f7f07ac23082b901363c647df87a3037a1c3c0694fe788c20b047de4fe582420bc27f1c5fb1f6d3f8600882d09fbf158c16842cb8cfe05e4165832e9fbb1c6409d4fdb8392075c0ac4fd982420bca7ebc6070c553f5608b813c8a4707f429185569fa7147c2ab4f7183fa3dc27e8c57904213f3e0bb85049f9b11942154fcb87ea14127dfc1eb1f7d3c561018f149f9307f42908f148f33060434285048e3f0e9c22846a7874e115436284c88c5304e438f87988c4718a435386229f8f1b4c1b84fc58e221d6a7e1c6d506e13f0601782149f7f3c64782818888d317cc2344fbd8daa3ee41b84fbb82ba04841864fb99dea150a7dbc0ab08753ed63d586269f6719e428247c98eba1f227d8c02f1e1d3ebe39187169f5b1f1c2a2471d8e3a1d6a7d5c47b09f11f1e3d287c69f531dfc3854fa78c0e0a5a7d2c611052d3e8e5dc84a317613e8606a87130c4d3e7e0eb815e9f3b3c647cdce9501a93e66239862e87070d841c14c3b89ce080461d4f718a42155a79fc7670e613ce601b8f0e9e6702a406a404983f63bea023c0470092078278ac4710aad3c3600587308b7f15c42df4ef783fe3bea773c0d30c4a1c4e38987c89dc318143154ec9874e1322743c0ab01a939ae24c8ca29aa7312c6ed82791aa5384676180a3015e0a4a6f9c607052930ee2388ec08e9f1d3c3d447d781da18fc16947d5801a005c085429186ce0a42220c0311be50e461c884408fa73ccc11a47d1870a3b9a3e7c3671e7113de29684f68f9b09ec61d47cb86b23bda339c52d0ce51f161b38f708f870d7c79f47c1870a3c323d9c5c91e291ebe0e58ec88f5b1b9470847a7870e1eca3cdc02b1dc10dce1ac8372850f0d7c143425f8412097a12ec20904b90fce1c483f28a8714ac2a1439f870e0e7a1d2c38707490b861ae82e08443081c110421d840e087210fc207043d0a261af828887df0e241f7478386b239aa1b7c35906dd0db61ac836c86d70d641b5475f871e3a1a1d0c38707410e8e1c383a2887714c421d44f58a5a13d2397c75f0e5d1d763af875c8e9f1d7c3a7471f8ebe1c7a389c75f0e25070e3d381c28e531e9c39447518f4e1e0a388c7a70e211c763d3871c8e131d4438447018ea21c02005c79b00151e2e3cd878a8f571f143e147818f8a1e023c8c7cd0f211e5e3e987968d631f5c35846f78fae1bda3cac7d70f291e363eb878c8eff1f5c3bf47498fae1d223c9c7c10f251e263e587888eef1f2c3bb47078f961c1a3c3c7d10f0d1cce3e787328ddb1f3c37646b18faa1ac22aec7ad0ab91cce3d5855c8e631ebc2ae41c38e62070a397c73303851cb639781c28def1cb40e1400b8dee002a379c6f300151bb6376800a862f0d6c18b431986b60c6227cc52d09f112c629784b0896b14bc25a44b38a5e12ca25bc52f096d10fe298843e887b14c421e43ed87120fb21f8c38907e10fae1c483ea8a8314ac2a0453f8a5614fa7c0c1f71f013dce1b18f729d8b14d476245598a6615627b0c24b1ec13d1e1b08f468707080c1c14f5f8a663d7a7a5c3631e953d6e1c98f5a9e3307d478c4ef18daa3bc2788c63f1e213b561ad8ed48dfb0e1c37e4ec786ce3b1a75ec3631d793a4628e8e909d7300dc75c429586ce0a5222bc53908ad13fe29a84fe88030e4420044518a721142227c539089d115629c845485e70d9417942f586ca0bd2242c39309090cbe1b1832e86530d8c194432786c60c9a246c3930919121e1c98486899714dc26544c98a6e1322263c537098d0bc61b282f09d170d8c74543b3871e0eca245c3930915130e29b84c2898b14dc262437d86c20df21bfc36106fd0dee1b0837a8aab14cc2aa45078a6a141a281c5350a05140629a85008a0b14d428245538a66154a2a8c5330aa1155e29985569f0f0e3c7c34f8386023e0a7bec4e11ef93e5e2bc8f069eab0e4c7aa4f1b83f63c6a765c5371d953b661b28ed89f2b04ec7c9c7a10e331f3438c458b9d1a08dc2c583e28e771f3439d47458f9a1d127c8c6070c593e3e0328bac9f1b08c4119800d1ef53e2e0fd83809f1307fc1c046ef80961bba148c6cf052207827c3c0570b2a0eca7c2c0b3015e006a7c1c3650c9a04841784f818a561b542a04f7f9efe124c25384a319c13dfe7bf849d0932338a7bfccf3095a391219ec3930679321e6438d31095a322a643c4a70946321a644cf7f191212b46974f7f893a12646434f7d82463db27bdc55f04253de60f4833702ce061a7bbc49d1c8d3dd60f5872b8f52061c3af872a9ed307dc7b4467382de19cc23d84f89ee719ec1944f7184c60ca22a2c52b0a893dbe30186010add) (ReplayFast.packedGroup 6 0x42e420d8427167a03344ee4aa19512109c55047a793d608c411d82331e8226ac86c8ac92172092454f8a8f151226bc20d840f0086280c54b8a930f6210e43d34ac993d608c41198a69935642e44f78a690b8e17147bd841b081e2c5c06689c294d326ac12490b90d9a1aec7a085dd0c5a08ec86c861914d2178c3dd86f1156e106c5018b03019a26fa534c36706c2282614f82b5122927be7a08af513b2106c0668b3893d708c41198f4113563e3485c89eb21ee27624f5c9ab04922b244f785c70b8a27ac4e48a6921ca2a4a4f5c9eb21ca28224e4c9ab2172031406489b91392100c4e149ef935609244f78a8121d726ac30c85e304e609fc86989eaa1b7186413f85e2940715fc87649ef9356092485c823b21b21eec37889ef1502186486d89ab21b203144df49ef93de280c30c90db8afe167a7c6c2310466436c20c89ab21723e3286dcab713553e367c689a1141f27bc0668a0e9f1b436c563c9af0192272255ecea907dd08c611889aa846726ac85c8f41135608cc4ec89af21d60e5c3b087631d561bc487c859f0c32187c4ee89c913d2101c21089ad138626842e4808104e20ab412e423393560d941b38f8d135643641198ac7151d08ce87e87c10ec61bc456389ab21b20d941b390ff0b3e15f41198249157943fe4d590d90c32187c5888b03084203145014ac78f821d8c3788ac6a1fb26ac7a087c10eca3b6c3b08eab153e434c53c8209018a033450e8b39084210245b28b250b8e09cc3d990fb855a178a87cc36506ce3e3611d8f8c90330ab41608818a1ef2a7c0628a1c958f26ac7a0836506ce43145638f8c9e8326ac1b28367049a3d027bdca6d21ca2b6a118c36506ce08c40068f7a936742e44d94f7b86ca0d9c7bd8232a1a70d8c1b2836704ce434c1324ab784922ada85cc24b217143d643e82a9110543ce27d8484a1e3010c03350ef801a005c08450ed95862a02875d0d906ca0d9c2be857f0472012c4df50e9804615fc1c3820b0b8a3cfc1cb50e78ece1f02872c36306ce438e2ed809304d9411682285a0a1c3171c39950df8b920fba86ec2491e25436e06280c7152d2b1e1248ac68f4f1da43d350d986ca0d9c86bc59500ae08e286ac5b70ccd434e2b390c7802a08e21cfc57f073d42fe30b85e294c30d8c1b28a5f81da18fc16a4a5d9db6179252bc633084218b2513c36306ce431a4f4c36306ce402a4d5ca5d144e298452e90d321aa26ac36183630d760d841a781a70d2d26ae52b90bf13d2297c12980c5135543561b1836106a1434e1b1836121a60d445308a26a1a7289c8698a6185b62982869d0d106c6072c0e983610d2a4322868c57917f529761b2836320e2297486890d306c60d841a750d386ca0d8c8388a5d006e1b0c35d8361042e15e486881a50d2e0d42868c2d714c1433e03d809ca19b3acc1d950cb834639ba864c1ab069d431e0438264874b15fc02183a4a18b15fc2d050c389723d32860c0e3021142fe85f8a5d0d760d94364836105b2289c52f8f1306160c342d881510ccd42fe1b18365217b0b3c16690bb8ac6004410a50b986ca0d9c0258230a0ef17f483b44818902132a85bc6e71fd142d636f85b90c5918e631e8638a1671adc76050b183923aca80dc0ad203542be0918158a15b00bc00d50ab811a020c217443b83ea02ac21d8544a15307fc1bd50a783021a1428150a18dc24282852c2011fa71b6c7e94fc59f8a0dca82cc20320b1428e32a82f4a14307f42aa4e738d6e39cc14c502983ea117481442e18c8a046c170509f860a427a745c2991ff21adc745509f8dc63bea84ec4d313213b760438edca13704b42654ffb83e23fea468c115022e234284cc0eb01ce07820d7c1af1e7605cc135509786ca0bdc3d6509586c605d40f0509382ea0cb2747c6b30cfe1a0c747856ea04339ec8105091a122266422e897ca123118422f8978a11f184405b8454a107420c482508d80e6085a845c39b042d418608d9060a113003c10b5087813e0fe42165085810e41fa841c4611201420681d8396a0ff17441344f3d86963cf27e1c1f71f8541f60f98f1d0da61d043a983728e5b05a42878f24845b02cc1168298818300ac05140bd82ce0d6c0f380c1030a02f4062872d0e3204da060c7250e421c6437b80c1026d41ee0208220a0c7184483145d98bb209aa83cc0f503ca061a83bc2ad0c4910ee21d87818f021e8a76ac2c51da941d61628318a0e715e42fb507181c20b32837c12d099141b609184c8a0d70ab415c88caa0d30afc15c888ea0cf02ac054891ca0cb3e1414c5063816e0a62830c64505bd417e273905d88e205821fec3fd02fe141282dc0170205415e1fa90569f5f3ebc0c250598dd2155a7d4cfa901a9415e35986b70a0a41560e88eb2a0870bdc77d86b50d6e410a829c151020d414602085811e19413e15688caa09b00c4051504b82463b22824c35b0e921bdc18c810f05860bc2823c1d10a094116378855ca083088c14a82930d8a4102821c223053241060eb82f29f4b02dc7d2503f84be0104005873ea07b1194478503b8b4240e63788762a06f00b4023801aa06b011c03b50338e321d5c1b94fcb8cf23f2a818c3ab08a13ef60fb8fbca05f15d45fd502d805e40ae2bc8216a05302ac06945238db6148a813c57504aa3c4a812c1c90701408e0b881730035408617582d09e7b))) (q (q (ReplayFast.packedGroup 6 0x43f24d8c5c704f208245758b4b07161ef2380c0070e02009c57f840316820324552470194a2001c52a8701072e2bfc3bec57b20251c063b186f10efa100c5a0870110e708ec01d47018e02167c30f8aa48efb29543be8afe8fd70064085477d967a12645a947018a6e14e42c0857f0ef91be60a68108895f14344cd400793ae1be43808027000e108c20e8a8d01922b92003c01f004e294436586b90c5a12bc0038aff07a22782003ca510d961ae431684af000e007c20b83d1138e21cc4e644af803e009c25787eb000f009c003800515be2a345a585c504fe3bcc77747eb882e1fac00f85c510e62a6c4e6861904fe0eec7778b0712db15fc51c4873803e277406489b107762a42257cb3d16a62bfc4f08b5f082e0eec5a08b15095e25b2380c6f90e0221cc54a4ab187ae0f442174a95806e2cf45a982170af6126457f487396061be21d1c43907451c2623d88f88e03275c37c8b3d0e021c2458f87eb082e126456f47eb952a032458d4709967a171453387eb0e1200e403e86cb0d7217743168b3d14a202740c184170af60854083807510e603140638a9a8fd7171403e83890d961ae42ee862d14a214dc1cb8aeb16962a3430c8eef0f723ac439983f108f61faa533c5c51dc91c062ee86f913ae025c36581df04fe0a0413c8a95150e29ac01b81a50216085c10780190ac215ec11d8269085e0a6475c824b0e01274621c87b91d62280a4dec5810082090410f48738a6614dc4e389d1139a01f42e286171dda1ee47588a0307e2117423d89888efb2c547c38a668e031ae436386690b8a01f452886f9167a076c0e68107021604c40af80e1077a2ac438083f10a6e11ec43947018efa3ac43808761072e2b6487889bc95632bac58489d121d22ac286dc5d104d526a60fb86d506e63bd47c046f993ae28f44d486f9168f29040648a2c8df31be451b802714a20e5c3b28edb083a29542e290db14591be620b86f8947343ac3dd46f98712294487b86cb0d7214e452084390846295431585c50c2e280c3f386f90e6126a64eb8a39168e28dc1dd89a9082e43b25a3ca51168e128c5244b478a7214dc51c8f87145243dc1e289a921fe2d1c51b50ff882e2cc25a3c241003e42024ebc9d7149a2d1c2548a36a1ef14dc29c85810afe28a45accf8714712d1e87b84a114912cc652083d1018e26a24ebc9d716b22cf45a383c907a243fc59880c713a143fe24b89d6968f2cf42508497168d2d664eb84a916b13fde22e80ab03ea3fdc06a4b59967a125c5754b4b8a6e14e42c0857f14c63e1c56c4b378a6e14d424649d7967a2d2c04b89d7086610c41e4849316b1275e59e8b4b21fe2bcc20c8b3709262d641e889d6a1ff2cf487ec499169543e62e885f693af031c4eb50f787a226a41e490ed818e2902875c6f10b39439607082d295f300bc10b43a3808a160c1d14a5194a22be286ec1a5020d2d3e2b0826a94a312b424c8b4f14a12be657c908b8af6422a3dfc0150fa51c2638487bf0bc9436629a85392173024c2ed8400a13700540514b4f967a2d3a417c45f105d3a8e1608ea2a02f2c0c86881aaa01314dc29a8b169f6b0bd41874f0781c20422056c0ad202d25b629b85391e0e11844b64f8d8be61a5a7bdc5f30c593a8e36985fb03e6117c75183729e831b442308f190e0f1f1c31346f38e0e1bca796c24905313c1e29985370a7225ac22f898892db11744b64ea988e618ca751cfb50eb11236071848c9d4315e47894e9f9d3e12b44f34e9f967a126450a4b3d8a6e14d45924b2981c23cb2592c0e3090d2c5e1c98f10962315e47e049b39366167a581c57920252bd62fb85cf08592b86342818106592b6e23a900895ab07fc1838efa8ce31b643384ac985fa0bca563d0390b3d2ade1218ac29543011410f4a97846e2e8a549c6df0cce2a3e362862a94d33bcc85f4a0f84d2159c11a414582a605140f04a0380fa17141f747a78afe1e9a4fac2e3046d27be33d869893d7160483d49e385c60b424ecc657213527261d9804d07cd270e03e85c51d3e0fba4dfc4fb1eb526e609a806693670ab410f49ab8b8e17924d2c5bd0ccd26861b18365059e158c4d089a517f6278a4d2c36306ca0b3c2b184ad17f627f24d0c36306ca41c23d3c04308720e8a119c5c70b8a29e48728b2484633d044d582310f4e08cc50e90b9003e2762119c9ab217208c43d389eb135615ec1198021003e278c86e89f4846726ac11887a713d615ec4d08025134a437486c89bf072a08cc4d790f914061ed476d90eb0b8a27223d3c2310f4e26e40118029134a26ac75c89b293731e9c7a089ab21b2270c4dc840f08120f824e1cf4113de2a7a4dcc7a7046626ac86c89c313722b544df841b141e033454749c395b6270c20d8a0f019a2a4a4dcc2330b8a15fc3d3823113ba283c20d89b91512090c30c859f0f6a288676d85e0941f2b842bd8a9714d23c1a4eec4391d423aa475147a7a17226aa119c231135642e411987a713ba27ae4f58023003e27f24f5c9b9004e26824eec9ab217210644ee8ac71341277600f8a0e8f4f288400f89dc8467000c7a089ab21b208cc20d840f084e2cf45948b65162210e4751876d0eee0fbc2e490d314f508ce4d590b90466008c01489dd134a15e486e89b2846726ac85c8f4121b22bec21083e0846326ac119823113d61e9c5508ab71356) (ReplayFast.packedGroup 6 0x345661680c51745319e63780c517e12cde35f86b7083e1a7459b86bf0d6e107c34e8b530ac609241298907083634546f48d7305b60b5c5c98c67178937a616d82d719d2319c6f44d75858223a26b9c7c10ec23a6c15689bc9a2b0b6c16b8c8f1a2a319e74482c105ee23a25a9cb5318ce359630c8b598d7e1adc5ac4d39984a03145cd4c6798ce094c69bc0c517cd2d4e35f86b7083e106c34e8b3716a52fce2c0859e96a738ac2548e36843f087c793857b1a4a2d4c13e827b18de12b460f4b539a4a15ec5af827f18be12b46074b4b8ac2157c5a5421f9e4e2fcc5a986bf0d6e1a6410f823f04862cdc7748ba2843f34944468619043e3ba46394d25806e083a10fc88d0c3215ec06285610abe31bc61687c10b0201043b084651d36184c141821e96a72fcc7938b53047e090c7748b9a96a7223430c8c67018a2d4a5f9cbf30d7e1adc75c8ee90d3222441218b3718e70b6c5c94bf38af63ae45f98619111a090c7748bdb095a2e1a5f9ceb916bf38ac2568cde96a73ba45f347ef85c61fbc4fa4b4785762392596c561168e2d7c5f9827d165a2d4c5bc828d03992fce5988249166e2de611d8d390b0215ec1298e4317f226ce3e080410ec21d8c74d86f113652d7e717857b0492094c7118d2517ba16043e09039156d2d1e7938b4716a72d4c13e827b18f12d4e630827f1c5d2d1e5a386bf0d6e2d4c11f8d390c322d6634c890696a7223430c8e2f041e00dc16d8cf0968f15842af8b47165a2d2e1468235002a09a25a3c6bf0d6e1a6459ecb3d11212d061468266967b0afc4834b378c32241a598c6bf0d6e1a62596cb2d04fa09bc6ba4b2d9c5e09cc6b24b1f8d7e3a3a58dc2b920292c5601383968877117421d4a6380a640822c2c58514c527ce28689f28ce30d8c3384b09858241f2583c0b31ce52bfe0fa8fe689ef143c27b4abb84f22aea526c6e71df504a60948a4c93d709044f54ac982422b22240c64f09012bce28c8fca95df08048004ae58a363ff23e2c6830f891ece10487b28f5b0d843d647838daa1e0a515c4671455299629a8e9083b7076c5324adf9ae60a1469b4ad986a22b561ab8175065d2b2e2bd8bfa958b18644464abb80f6171c12e4aa59ff2099254dc037034a042a54acebb02152a461fc80b108a12a3632b906e950f16142c386ce94ef15d412c4a738a861e0421e4a7183fa154a535c6c50d7e19047b74a69839e071c0d545d38ba61002531c5cb0ae215ba52dc51b0915295602881e0949b08a41794a499492293406380cd188d29365bc80c9177129266e38bf3018a31ca520c581043d28f612b8fb0947307bc09d4a378a5614bc4c547f981fa03ec3fc4831905a20c441684d1131528b6304856e9457144c1fa90570aae07140e485050d7e3aca3e5c6d50f9528a6055845f0bf610f2512c2030dd21552510c08704d5286635b86bf0d2d285636b8666941b1b8c56a4a0783f60dfa500c5fb1e8127ee08e815693e705a44f349ed83d6061a4f3c1eb031127261a490bc8fcf1ea43ae8ef08d8f09247e846b9857e03520edc599000e422c2cc849d03b612b429b853514c62bac124848721763d520edc0f103b614dc3638535095a298c57584a707263c442438f5515de0bc400b856913921ae429985370d8e3d743f349e1893a001a4eec34b0d35275e070810a939b03c400349c9849608da4d8c1a1020d265e01d83e28fdf005c168462b88e618aa3f6ca210ec91f9e33484ec8d83093c7ab455d8082019c10f8e9b0df514e60188108839b021c13440078d82294487b8007039a1b2c35c84130852107c51e8a550c5629041c485c50c2e14e4875855c8a7314dc29c82070fce28a421c8b588d83001c0e686c10fde1fb2494c9c907b91fbe59e8499157d1fb62128aba8d83073400381a3020e414c212841f029a0f9a003c1cd000e279c5288997140e15fc4fb8929167a285436081a520a6124c50c46c1944a2cf450a838b0d821ae429b853513f61a647a489ed21b228342e289b10f7a1fbc23d87ec936309f44f94997967a285424c849314020edc50c49958b8a1cca494ce9f08462802380c20921c1073636086b90e021a5c0e644f181c23f7c80941df85a20cba0e6c9b10e02001c36586b90c5a29440e681df150512be285899683bf077c30c8aca83bf2b142998535132a142c4cd41cd9d72404c2b085630af62cdc0e690fd15e507360ef86cb053214cc29a81cd139a24a425786190c3e28942788409168112be2578878939b12a454641cd83be1b2c14c81cd13e62a945468a5b0342027c1c28581150e09a47a48a6a839b14d429c8929039a43642008089144a27b430c8273120d073635c81cd086613c40d086190702241c4e3c2b512c913c659684f116a524a647e8995054224a24d8c7010d821ae434b8a5514a21b2c0ef86b9039a28b43168619120e0ad414f82b112ca24cc45e8f2d1df51c060038b0321a2279a003c0070e02101c5818b468e03001c38089b1138e4364515840b139a28da4e3c9b1138e29240038a4d095228dc2018b30938f26c400389c7094229324e3c40b094628da4d8ca510e02001c3be89b1167a43644e38a7116962bac10482790b8e0e2c534840515c9271e86c89c7139b009c1cb85c704f23b924e3cb3d093229ca4d8c77d21b226c453b8a71167a125453949b18efa294459e89b10952)) (q (ReplayFast.packedGroup 6 0x41c6674c03819615d436286b70cd238da065c8dd043a032c7478c5083bf11ac76040cb843a237462882530aea15ec0658bef1c6e0c2425684a91722437460140cb83be23740654ef3810e0a4a30dc1c9033a3b0c14940cb98a2186c30e857501953bc607a8ee59f2a1512065c6b70d8a38dc33382ff0612032c75fc2c11011032e26682c10196233c08a84e511c639ce2a280fb1f2931462ba8d25041e3c9c008802f16b2158c83482fb17870b446288bc305b22e42628c56305a2031460e82d918a135d66ba82ab057a21f26bac883054e231246ec1df0aea1adc362861916f2077c30c88dd1aea0c144824deb8a3e1a5a6bac21d03be237430c85750662239448286b70d8a199c17f8309099a234c409811509ca23fc3c187570e3203ec51c4ba383de13340668a97172f139447f48dd8c323494446820f047e090c0068011005e23745cb8904968f2d1c4464b9785f62d1a46ec5630abe08dc1688b8105b22e5a0efc575043a077c70f8ba30aea23741298c05041a031463f89050612204c73980fb19f931ce75d8102974715d446e8253180a08343bd856318e62e8c18182f71ce633f463c82d91bd531e616782d1068e37a25d1ce37061239cc2568cfc91bb15d41078f27005e31fc0628c0483bf077c46e85750d8a1adc5bcc669120923760ef88dd04392d2e7c08ef50f052a5e36a900f0f052376482855f11ba239418282fb111a083c11f8243001a00bc54b48dd8aea1b1435b8667099a15ec19886bf05520aec446824904a60bfc18488d31026045446e8b4b18f203ec4838a390d2e1c642a387570f0623fa5a5c57b05520aec446824904a623745a58a19120d23760668bf1165a2e8a0efc21d11ba077a10fc6bf0d6e088c10f841f0d2d077e2bd82bf03be2de46ba824b1c0a347c62e8e9f804e3a462c090809aeb077c5ec80c518b92de635b82bf16b23bec0ff81fb106e200408380f519a1077e35b861f0ac2157c0198f2703be092c5bc8efb0392067476182930c2611947074b798d7e1adc5df8d750d2e069c70841df8d6e3c9c019861f0af6158c2b0855f14ee077c77d81c5033a028c00c80891d220b44111861316f23f32748c0331d861afc35b832f06aa1a5c5bcc41f1c1d077e35f86b7177e088c146821f0d2e069c051834f003202140ef421f851a1afc36586b70d8a0d441ab8175033a087c14848dd843a2de446e8e8f85ee0c0c1828b3da09e1844198881511aa23c448481150a620d341a48853167a236a63ccc79018a2fe2739c1a1020637a600c80a296f308745bc8de91c6f0b044734de991ba094c18486b70d7e35d46f486969c5703ec09d4de9858220242928107108e03d45c980c5183d087e10f832e977f0ab416088c496f3087446e82490c3e1afc35b8d750d2e2d2e20f8b7891bb237415f888e91bb157c1988575041e00340178b5905f60c1c11b88dd10fe200408a89b30c2222145a58531069a0d2441b8881167b03d405e49b3855a21f246ec243177d087610e89b3167a237413e8de891bb08744d98b3d11b9388e0968e2184460bca6f4c5751bed35ce445880109a6221a6b2c2b505622282633c45d11dd2d6615f82c111052cf635f86b70d32158c2b08575167a2d6413f827d04e631946b380871442319c6b1c2b9138d351e0668e2c8deb1bd43e04b598d7e1adc34c8b3d16b235d4691c305121134566ba8906978b107c2548e34967b15d459e827f04fa3c9c6324b4b857e22424d9c21d136615d470f49b3843a26cc5e28b4a98cf1afc35b83811f160bdc0e280a31fc20caa5e2c6bf0d6e1a645e2857504a63014106824916b235d435b83811f16319c7618c73818a31fa633c1c91a8e0a4c6bd8c5f850a23325a5c21d136615d469282db19f926ce2ba8e38843b26cc10e8b4b1ac92f8e2d190e70f6d2d2e2bd8b4b047609cc13e827f0c3215846f68c531aae021c1348283051a2cb468b4b4b84e609f413f86190ac237b46298d57010e2d2c1348d17050608fc5964b9b855223224d9c9b3043a1adc35f8699178a37e24d9c21d11bb1adc35f869906fa35d45ac487991d20ccc46e421f81ca0b4210ec21d043e26cc43c4b538ab63bba4d9c23b0ac215ec124825316a609fc13e827318be2e6c2c089b317b6358c55b80870f62345413449b38c3e15844d98b2d174e0a0c0e64b9b819a2e6a5a9c6bf0d6e1a6430f890690f3187c43c4b2d8b022d7a43cc6bf0d6e15ec129869910f22d4a10fc21d165a087a5afc59f0f621edc74d87671d5e0e5a596c61f0d7e1adc34c8b2d04fa241a596cb2d04fe2d7c5f1823f1e4e30925f1c27f0af63c9c7748c5e96bf2d2c7938c2e965b187c44682431e4e3ba40648b72843f187c35f86b70d32087c43cc87916b1087e692857b16bd0876596821f043a319c13f827d04e608ec2bd824904a6317c20f8be298bf317c61289b316e52f8e30c8561081231cc5f18bdb1c42358c2e280870bc209a43dc8d1585063a6c4de4be3936612a45f14c739a422e6c69187c10b8a1fb2633cb2d043a087c35f86b70af6094c34c8b53178b0ae443cc345067e21e47c5896496a708ec7158ebf13662f9a10ec21f1aca087259bc027158f2b1c1cb421d966e2d4c11d86bf0d6e15ec12482530d32319c2b18d15136631cc5bf8b15120e16043b08e9b055a087416e8e8905ae2f124d9c5811365) (ReplayFast.packedGroup 6 0x23dc40a88f11806235408b81f106ba19142a287a10f3a1e4435884b508f214ac35f85f9015610ec37b83e909e6058c28388faa0870bdc82187af84461eba711d0ff1c460c1435b86c509be442e2de866e9c471b1487f8e230c22442435b8fe9102a240446a86d1022a13540f88e72a213118422f88ec9c470bdc7114f9589aa07c407b8f9510c1441e07d80fd0fed441674984c8a207139482e510188e23f4a87fc0cb042143f68348904a1ef0aa446550f5861243c6275866ea1db02e40f050e98a32141244cc2b1053e2262800d001106d279e4f3853ea1c3022c13450d983e2045481c48938b5a224a85ec0f703153f3e28e8fcea177233415488e8a137201c1548808a0fb238c15488c68de71bcc04e472b91b614440b3872b0a7d1eb618287aca0df3c1429f50399f2a14fa449c5f11f310a9644982b105760a944624893a1ea0ad414f8892a04304b417a501588ea080c7e940cb819616b47cc85f10195403e44782a51195400615288409ffb046c25a4fe78d2a41627e5cfcb10793f8615888bc9e231adc3628f109fbf3c6c4cf4f759eea150a157c2af12093f3617d86689f970ac442849e79e0a279a42cc29f10b13ee635b86c5060a19a27d8c2b9055a231a7d7c2b510453d7628985509eaf11ec25a4f1189ca199a779c4d915193a165048bbe8f071b547dc87829833045407a8c189aeb1c7451c4c798da2151260cc1e51f5e04ea5cdc5150a090a8e5048bbf05372e6c47241b5836a0a6c6ba88e505462322065c579019530061a2886897872de40f04bc197fe18646004b59895a30624fdc56513f51ece14287b2968f06040bc848a95430e641f049b3825a0bca416c4db0cdd1efe16088de8f37160c550461b838e1322309c2c1119d06d614d8d75111906367ae85048317062c0da818c8af70afc15c8836897f33c44d9888d054a232210fccbd16b22d1a10ecf871e160a4a065c21d019612fc10f87bf18f21adc77d81c71fd20e0c362857b0aea00bc12586690c26186c1e083d7028e132415c882d1331186e5e0856117863a1436286b70cd2184484846138d6e3bec0e483830ac2157c3cd861b0112184c2328451078a0e9c418814698f3032c25f8c789d0b09a4706c093085d31e62ba86c50d6e19a45a04bc398ae09fc7074b4185723daa3dfcee9043f12fc065821d0d6e087c5e18efb038e31e453b8bc10ac2157c36686c5051a1efc5a04c798aea1adc362866917470ae45d14bc3997a2f0c53b47bf86361efc1344bc394120a345e0cbc118ba09c46b04bc184fe09cc618421f897e032c10e821f1e4e16d453b86b71df607ec0e285630ac2157c35f80331d5a2f0420f8a1906aa0cbc63c822317852f0635b86c50cd22f046adc2b9055d2f0635b8efb006607fc4d885611d5a29dc2b1822318f2356c0668bc105b22e126adce0f04e6356a10fc4bf0196087479385b514ee158c706821f14130ae45044e0d8d8a1adc3348f6b1a3b3a1470786191c192e6668e8bd7047e2e6268ec243047a3472499c29f12653b8e0428ee29d5b28841a38ec29acb200c26a88b699e30ae47ab4cbd8572359225fc4bf0567094c77442a18a321a5a14dc29b056e0a841598892853b209426a896085370a6c450829d112d302e02b823492a702bc779494d8b0226f4756859e922b1394273830e8ee3253422e895e897f12fc238821d01963c4425f87710aea254c36286b70cce11647b58fe9122a271e4cc84d51065245617b86b71fd21b14333891492a708740658f11097e11643b88953056a116426686b712c63fa417b89158d7e1adc4cc8833127e267c08a834d0d2e146448a8f4892a7133418282ff0612137c15a895f126e208c4a981f5022a03ec322813b0e2a1c643c687a1096a125c29f47718aea1adc3628d25041e3c9c00680110ee2199c5d1477197463d5c6b283750ac6157c36686bf0d960bec18384df046e0b440978b7903c20a3c19782b11136200c44e80fb058a302c13f8cbc897f3c4410e80cb138e0dd42bd857507ce0f842af86b719e209241068fe905ee0c1425f8611055d12fe2b285630ac2157c36686cb0c262de43b884bf097207847c2899f069a0d2408382cf01dd33c61078f57001a18441d984df17470ac445d49c78af615d41f383e10abe35945048249138e33c40fe854b1745271e4e38f6b856a258a4e3ca091aca157c18484df0ee208140cf8a19138d2de60e88b7905253d760c0817706a93d5e14f82b1112d3d5614f881c9e9307c429f87a10e3204ec07a8876922b3dac43b42af853e24c214dc2af05362452788c2b9019533c61f083e709b21dc630886cd0d960ecc78580150ee133be6788cee9bd71afc35b8dea9d1f395430c8e5699e3187c30e8cfc99df33c430c8cee98a3003484d4c03902a240426988f69787119430949b3857e26ca3b8c0551ff21cf414946fd8e721dc437e4ba394320d5a54bc1f7152d2e5e156880696f30c7c0478ff891bb0c7c13540cb8d6e15d446e80cb16f22e5c77d81ff03f6204c6288850972f24142ba8563060a0bec692820f1e4e00440178bc296f3032c2ba86b70d8a2de4065821d11ca0cc4482857518060bfc4698b970612204a5cbc11503de1b1435b8667099a2e8c09e87190eae1e0c5cb4c0385762232065c8dd0aea1adc36280cb0cd2300c77d81ff03f620544298c5181ea)))) (q (q (q (ReplayFast.packedGroup 6 0x44c65d68d9d048234223e4c41d0d3518863e486209f8f3f1c735c7c91cd5437e04090de99eb129c250849319e9332666084991991163e2c78234a25f12b46594b8b895a12746fe4b89a25e2e2424c8b8aa25f12b424e8beaa25b12b465651259b76129c6515121806210f288ec49d095a36e2736cbb91bae09046884e5d823a057a6d8c4a309323972076c63f01d935566a682791b6109d613a8e6d1aa9279e0f589e6a22333d424c8ce4a20b1b4c1b94e6b8da618923e3ce6b1955188e3e386229f5b1b447d650ff83ee1b542a28ef51f85188636986209ee73dcc8928f4aa1ef0e3c1c683e283bf080427381dea17701d412c509b839e075c04a811c98af12ec097422198ae03145e74045808a088284bcc8b050a325a83ec33b10d9412e2388550a07307dc2a2501589c2412a076c0ed0915186e30d8ec0876307142ab4059876201627a7cf4f12c60aa44984f4f85823d3a40cc81910460aa440e500f8756016261bcc29050a30da7fcccc705b637ba4f3c16713cd3f8619682d29fbf0cec4a2426d811e09b2717c58d07652fe671786191c592fde5fb861f0c322fe25fbcbf70c3a301242fc85f12860cec4344e8f9d1e187c30e8e6684db17541364fcb80320b4a7d8c015001a08a409280589bbb32fc16c8ddc9f1b1f4c12c4f6b9ce64412431c3330682218a223c4470b1a0f8a42fc3410666217a491c34110b91b2e36686bf0d961adc4914f53810a020c0f04bc3806a028a43bc6cd0d960a341478bc28e7b1b34365887721c21cf205ec0bd21fd29362ea826893330b14830497d87c20f9c27083b29293023c0f0435b89c241b205ec29b056a0a6c15c835b0d6e02f47f4896292473d4c11c491d89c23c02489c45921490d6e30386b7017a3fa41ad490d8472226600682168ff703f43fd443d81c6040a157c2c9061d02f614d829f017a207c14d829f017a0abc49a435b86b60a6a157c0bd05360abc1adc29f056a245a157cf8d017a0a6c35b85f90d8a3c6c157860512fa07b44a4885b123a24b404d834501ea419c298845d113229341be81c70692244c1ad8167030a1c843bf86f7087a045c08a839d1246243476c87d709952266302891d08ba0a6c44c8f1b10b603d417b890d022a1354288903892fb02f47c69015055d252614f829a90ef17541334833802a02cc7fc40bd8c0e3e3405e8f6b05351d3e15a895e817b02f43038f8d106502f63038f8d1fbe181c05e8f8d13323c7c308897d0a620a6c43b8ba3208624fc4cf811501ea0d248908948862f07ac0b38c790e9e0c5a7a4c0331d8535a61e8842a9ac335a413e826f1ac135a66ab82731bf12d066b48c2e817b14ec29586070c220a6c35f86b716823e347b59091127e20cc08a8fdf10ee0d1407a80bd1292267c1a4869b0a1213547a44f8d85720a6a5a0cf8d0c0e0a6c8218b409f1b0a6c3038ba28af715ec7e5472b85723f8214dc29b0e56423487f49a5884e0f9a279c3410e590a6e7c684f30e560a6c87f89a50b723c4483e4f8d89e61cac14d90ff134a16e435b86c5213619a487f872b09e60bfc7d881151f1a233a7d8c4f321fe1cac07d84d503e20a6c2dc90bb1f62235481c49a58b723ee247dc7510eb50a6e4d2872b09e612fc47d829a8e5713cc39590f691ab1afc35b88d49f1b0aa446048d58a123e32395c8d50e56032c85b821091ab2694482472b902a13cc87b911110a61cac4d289050c0a23c429884f301ee3c7c807909711aa0454890911d11b5445636a9114a257071c26351298a4a17cc50c512786820ccc422512582fa09a2742c6bf0d8a0b2474282f48e5713cc39590f7a1ee239a88ac3412229448e46183331189448619d80bca23f07141c0472b8e56444678d89088e5744644d286b722223bec1be81e30662241440a890110a6181407b88f108ba1cac88ec3491211446e1de84caa223444488cc81509aa2402888d0ff05ee269448288151202214c46a860503ea03d4288811511e2117481c4fb188b217cc3174f2582ce0cec7924e85839e0cba5cbc5cb0bed0aae1558840945b183451649a589e61adc30a84bf1d0a3fa45cb89a5213e0c1471b81fb06fa3ec419886d109aa444488ac51101ee3e56430879f0e4627b40dd8f94a2230ab4420506b8022085a4d2d06b09e7444487f84f30d8a445435b89a4a22f144c47c511589ca13ce30384f31209444e28f869aa22313cc88990ff22221adc36289a4a22743fc27991110c0e444c8468812a227133487f84f32222181c47f81f50c22319c88988f5022e16f407d8fb911ca1b54772511389e6137c8884f938a2203dc29f8f93027144463038904a21b04b488689d8967b33ec30c8cf889e743fc2798b3d221f1adc36284e5134938de101909e967b13cc87f86b7167a38dc61d8ebe9c6f1adc7f48814967b38dc09884f321fe410c59e8f1ea21b18fc17a4ef1844a0162309c11503e23bc2279c4f30c2643d616088e28f7f0b2417a461389e643fc30987bf2219423618486b70d8a4232878c22305fe0962846c5bd21e11efe35b86c51d7e16f487a461389aa13cc88686110f7e116c3094e7387260e3c2614613a11a07c43688e730c25423687f80cb04460bfc2de908d04b139ce08a8e72a21b13cc71b4e23872618fc2b744f3a1fe13cc47dc5bd1f7113ce4808e230c2243fc88490430d6e3fa42fc852b0da2) (ReplayFast.packedGroup 6 0x25a622c84a9095a12645918a4b16920fb41cf8b0d218615ac1e2879913aa29d43e08ed307e50fb6298852d2339000e3bc83a50a6214b422c8969085a27044e289bf073e1db43b487770ec20e5c001802707da282a4e2c499138a1334298852b073a12e44ef861508c61e1c3b183970f82009c8c949df89322714256878513be46ac4f291a501c615ac24385190bed277e2568785231a28ec2fb80e30a32121a4e2ca1323562c724e0c9ff15ba463c3ba876b018e26ec1e2919e937f28148d58b0092d31de41d2841112d246644ff49698952286c01383970ec21da41cf89c5078a2c323bcc3a513821de420889be8ef314bc2958459085a25a425189ff15ba463c3bc87750f261dac26b839f018e129c249813115ae26ec51a8ae9005a10f428d85211ddd270621489bf937e128c2508af0937f2bb44d1c4a916ad25a65768a1723562c821d2d1b313be109c20683a5142e2c848c787750ed6031c4e983bb137d0e961e889690eea1dac1d280c7076e0e7c4e043a587a214bc4d183a5076e28124b4c3d112d1271650d80c713a925a64b480c7231e27124b4c9a3019a27c23ccc5310a5a14bc2958a21039a1e64229896909b225c24efd1b316ba0f4455189dea36746cc2508b63084a102c5118b2b231e1dd43b5839f1626031c1dd89dea367109c211840d0942286c591918f0eea1dac1cf8b0d018e0eec4ea51b18dc215424d3c9d3094e269a8d7ca4b094e2d5a523c4a10956291a8cdc3e9233546b63b5839ea357009c8c78ed3072d463625184ad093246328c9ca0513460f1450b518d8ad6173c58e8b011642430c51d43f38a6214b404085c907e53bbe298852d0a5e14ac4c183a712e13a762e291911d3a178255bc6df14e3192c33349bf873e2c2a3c2c3990f091e2626c8a708f0b15e48c687890a6214ac57e89bf156e1e148c98462956f3ac48c8841315b926fe3c4918d0ac611644ff842f0aea26fc5768af70a6214ac57e861708c61e143b4839f15ae1e2c3db87870f762a2c13f8eef0ab62adc1e289ba937f129c2498a35137e2ba28c6c789231a15d457b518d8f1246328d4c49709562ba48618a34a3471dac8cfc39f15ad46362b18af1231a15e457e518d8a6214ac30b849708c62ba43c28769073e2b5c25584a1146a430c5764789a33e1e242bc91a3005212a42b18b6314964634251878516ae1da41cf8b0d0932430c5a451a38af20e5c3b18787231a12a45b1518d8a6214ac8c64789a33e158c298852b0f12009c2518499072e1d843b187691d621e1c1cf918f08c6185c2bc8b5116262cac5ae84fb097212123c4c499233e468c2148788a33b1db43b487770ec20fb400183968f13467c8d185090f120e7c25184ad23391e26298852d0a561db43b487890eee1d8423183970c2e000c1f6919aa33b158c298852b233a118c30b8b5114a62d748618b12a33b158c298852d0f0a1e1c7588763072e000c1f691a9233a104c58e90c31601468e2b185310a5615e4511861708c61e143b4839f095a128c24c91a4a31f14c4296918ea33f467c2ba91a2a353104c51d51a7834641328d2ca1313ca28148618a169547033455151a393b6468c2548b60a34712645a6856323423d6c2568a4ea34314c429684fb164e1f043b08eb123220fb45b3807d0852287a8cfc575005e128c256849916b6293c5a6814f2181467625184a916ae2d144df8b20a3372d8c5118413165546660648a8aa32f022400d5195810e006a8c9c61d15154646298852d0b8a0faa1cfc5310a5e0e7a8c7c07d07d9463630b846284bf1b942a8416b80860e8203fceab00fe097c0b586eca3171b741be43f18b8a0fc28c4c10d147a15d4809825502b9461e27191529ebf1b847af478383ee1e0a871d0e31d6546161b2864d0d9d460e303913ca30308042a9517f8d6e1152738ce71047145f632984c88bb30c842ec517b8c720b3a8bcc63b0c6e1b3a8bbc64f0d9e18ec265517584aa04328b9c4750c6545c633d832e8c5716dc315516f81ee134409d87738ee612d28b6c6490c8e15ba312c5fb08be18927e2c1f31f893e860f980ab0da617ec22f8fa0a2d70c047ec51698c96459e1d38ec922cb075c22a516383e6019415d8fc59f8a03528b0c2c1220911be23786050dca18ca38ec71d2209456e2d3915aa2bf1af426f8a14a2bb116431951578da2455a8adc5b11dfd456636b8696a0db0e9c8474aef8c960584183906d07822bba8abc1f508c215128aac6950355454e32584c8a2a3173c200514f8b221b3a0b9c10101fe0d9c7c281e102e6400a233c467211d3bc60348ef09d030bf4740514d9f8a034a8a5c12102ad451615a8904a27714840fe9144a25b239c15c8962a24b44ec8969124a29314840fe914789ce45162388552a26744cc6de84ad195d450e2af85670bed45062e685f6a0371afc35985a50c591d0e73b8da6815b02b480d85af8ea21d0a2d2c5a50b5e3bfa274c20109d244fe3708ec0a27b16e4890c6df0c65346611f8d1894c70394531510d834644825cdc679173543de32b910c9fe317fc7f84fcf8cf23f3a4d9c6571365302e2ca8c0a8903049c2404f37a1ee3cda223d0f7088d44ee2519124a273133c26a880ca26f32cc16c8d8aa26b0e9c546511d989a10b2635c49d18d51f1e88e87c6842715e41095133895612a465146218c424412735ce6b2209)) (q (ReplayFast.packedGroup 6 0x455c77a91608907071c77d44638d4a1a8c23d84b509f21e5c3c7444d9ede18ca1ffc6db0a2a15421fec5151d890fee016810a82f705fc0bd43f38056465a1f5c1f902b10ebe27683a70b3a11521c9c1810d0a0caa1bfc30703fe0dfa1c6c64b09be3b2210dc3a70f0d000e22c84630ada000c7ae821b000615b4231878508b21ad43598e73071a154c0e281c70a0a140c7b6847d07f50e362b6851300050a9e35b86b522cd086e001856d0a6214bc10d86e1145625ba10dc45908c6000c7ae856c824f16dc31940038ada118c001852f0a561164093838d0b0e24f41d783eb074e0cf41c98eb313160e9c297852b0c0a262449e8453123e16f44568c0b054e449430285bd0a5e14ac4c4891f115a0a9c4c68fcf020e3e0c49d821b14b10e4e297852b024e0fac1d383a9075e0e4c3c2852903ba11341f98f4d0c6e28dc78b898c87e7118c1f58003071a161c1e389a7019a44921f5c459024e118c2b6838d127a14bc295844f08a21b140eb8ec9132626321d7c4630ada0e3449e812708b2270422c84630ada0e3449e81270a0214bc29583a707e50e362318003071a0fac1e983fe871b1e14231856d024e0fd41d7800308b20ff430683b9089e114405880b5024e0e342b68785145a120c1cd801a8c1b2d6c2538a4e87fb0fd41c6803901c618344b483ab00361de41fe460d81c600e428d810a8a5b0e9c80a86c5089d0fae231856d024e0fd422c8501084a0fac2968493018e273a296c463018e274a1f5ca130926285a1d7c1270ada11641d4860d07ea113a093c97512e61e644ba83b90a6214ac3c2800308c615b4297896b0fca049c1d7852d0ef225c423e856f0b82249c58589d307d62c82493c56d024e12844c1892713a9260e298852b0f0a000c231856d0a5e25ac3f28799075e12843bc897108fa15bc2e08975077214b44c18b23161a0fae02183a10eda1ddc1f549278a5614c449349758006118c093879916b6276c2508b61084a031c50f49718a0e073c26283b907ff2d6c2498b4c82f705ec00d43af8f32049c298852b0fca14bc4b5856d08c6000c3c2845912e22d6c1f28493075e0eb41ff8b4c92e31e14298852b0fca14bc4b5856d12e211f44b983fb87f615ba4b9c52b0a62261a4b8c7850ada1e641dc85310a561f94297896b08c6130c1fd83ec87ff11fc23e84fb0ade0ffc00d8039148e46ba3ccc56d08c61e6449ec93d094612842498af109f62ba249ecaed093212a45a284fb16ad1e66298852b12f614bc295853112d615b43cc87e508c6049c22c83df07ce16243c2847d12e215ba3ccc5310a561e14231856d024e11641f383df0b1214bc4b587e50ef2141c0e784c70c9625e2093c7850006118c2b6893d0a6214ac3f2852f12d614a42c383c7130a25cc26284c30f32073c0e381d9024e0fb428383ff206d161e2c38b5a92e714ac298846312e600b45238975235d25ce3c2856d0a6214ac0018463127a11641ee89850a5e25ac23e87e512e6073c74989830a0a0ffc2b789878b4e25e24c2c5310a5619e44bd49838a5614c44bac97b0a3215b24b9c4630a5e14ac298896b22a625e24b8c3fb0a3217b4215493d8a6214ac1e98b5b09422d84493c51912f51b2e0e8844b0a0d15b623185310a5a14bc29584590ada1b2c4c189711dde1e1e26284c303ae1b1422a46cb8a5a14bc49389870ada118c22c86cb127a0e9c3c3493da27e192c895492788b2118c3c5456d88c614b429784590ada249c3c58986924f1164231856d0a6214b436583a712ea1164231856d0f171b6c28f85508d9714c429686cb038e072426491530d8a11544b946cba27e3b0435a86b7099245943c3458789462bda2b6c45908c61e14295852d0a6225c4777908f124e14bc4c18a8d127a0e4c548858703ae039c749812b08aa122c1cd86cb07be15b401688b30436321a2c3d17d1d921b14327844f07ee15ba231c52d0a5e14ac3c5858708c6260a3ccc79915d212b45214799893226122f0c44f08a21b142cec1d70995161e2c3800308b217843cc859d1383113c22886bf03a2141a3ccc5e10b0e11644e0844f08b2161c2f089c112d214643cc49c180060f0c1db83c515ee276c25491a116c1264e22c89928f3317843c587850a5e14ac4c683930f31264e28c8968930b127451a4969889e114435f90468a0313fc28086bf20a91eee0c08fee8bc31e2c297852b0a6217844b5479988fa28b23c5c4e509b214b4297898509b228ac298852f12dd0ec636d83b08f0f14c42968972876314541d88b9a8ef319f4340856e8b0f14c4297852b0b0e0fd43bc896b09ca25ba3bcc58707ea14c429584d90bc3137c4bc45878b0e14bc29689850a5a14ac29784e5130516761db83c315ee12645a645878a5a14ac26c846389be264a1f6c5870c9e15ba001c0030c2e14c429584630f0e1e2c3dd87b7074b16742ad85e080070e940018afd09462d7425484ad09322d8c5298b510ef212e4589839f0ed20fb43b08b2b072e009c8cd477981c614bc29584870a260fce28c898c8007000c21483a50ef225a4578841515ba14c429683f30b8215ac1f591a923461dd21f9c3a50ef2000c4b4842915e2125c57484ab146a038c20a8add0f0a14c429584590f3229bc1f987750ed61e1c1cf846315ae18548d484b90bee18ec2438fcf07fa41324b4c415085225a24dfc0330145) (ReplayFast.packedGroup 6 0x18ec2424a5f8b6e137c55b4a5b83f2425252cc2bb108d294652d81aa949f1a3c34486ce946f45e42454a059c7e12b467649fd83d614347ba49ef8b96173436749c79ea643b24b9ca3707010016588800492632e8c87e492b8d6a3bea490c60f0ade174414b48c981ee20fa3fec0fb01fa1ff244bcc6711fd2076454845d116d1ede28c8ec48df30064084459f8d8a1adc33743f383920a5a002c3c1078e18bc1f98005071d0fce15983c7078a19b2002c2b3078e0f143368ee904960acc1e383c507760f0403a8d1d02c218bc4e38dff000a385a1c7d12d0582451212ece7717f1076e26788b081231b744f74079892637f2015c4a119c900161e280050056013625684a319f500ae01583c501c636c2002c3c50df200ac1dd80790b3e1ec43db8eab1d361d9c1cb804d00123abc14181db01c60a0c2cf87b70ece0e5c00287b100320e142518499012235da0edc397005200141c28019078a128c64b80918e6617041344079878a00ac1dd8581009b128c24c8c8701c634ea015c3f300ea09740ed838f009a00bc00d807901221be41e083bb078a00ac40e8619112e0e5c0148921165a30a44648c8a924330dc04f8105212d225e30c8763140a1bc4139859f0b02340a40ec61904fe281458a43f387760f041c7804d005e006c1e3862f21560fcc14984be8f67164432583b287e70f041dd802b80563832004c27300110976251807883b701e41e083c503b6128c72b41db871e0134017801b012201e437c83c5078e187c12e81db1a86168c3db8767162a30b4042808304621294248849f191e34fc4958d4484bb024430f838f009a00bc00d80790df20f142c0859f0f6e1d9c58a825d010e02140418b2d072e0a140148a7b193629f409f810884bb128c63e407987820eec026838f00f20fcc12e8d7087e70eec03c8d35050a02441e08e430c3e1be41f980c918dd0fce1c7804d005e006c1dd83c1078e18bc4a9889704a6381203cc3bb00f209cc1f982b31ab10fce1e083bb009a0e3c12ec02b005e383400d402b809a0e3c015919480130a142e38a410012097203cc0910df2186449085810b3e1ed476d87b11d560f041dd804d071e00bc00d807912620fcc0438ea50f663bb44fe881c8f6738f43d98d6c926318642c0859f0f6a3b6c3d88eab126231a44b98d6d01262b0471e49319c1a18642c0859f0f6a3b6c49890be93fb0a1412e49318b8e032461a492187820eec026838f1a5a00bc00d85a30f6a3b6c7768d2b012634042e390be9193027c081481d805601341c783f30036021c6b540918df20f041dd83c5078e296452f881d012202140078921010e18bc4fe8a4f126234cc72988c91add293e3178075097d27f60438d411cce23246bc4931810e003c2528109191a326467e88c9850a09cc464492194a23a3c490861d1ca62d9424884a5093e39846778e69125704fc886492194a224aa40ec04d071e42b2048ca51001e20747478921085e0244064892b9c822ce449584a5027e33ba495ce41094a293a490cc7f0c3a31da40ec62f085e024c530889713fa01d440e84d109aa24c4490892b0dc229c2530cadf019230ac1428c3894bf0f041dd804d071e00bc855801a94b30e3c52c802f1f09296614c802f14a7032c10b4a4f821233ba4fec9fd1ca9291e13e85e68df30f1c1e283bb0df1291632584c68df300bc11d8fc10df229146988d33190e124c68c814d218234ba522c23f1c06393424984a71c92291c67346f98946126437c823f028e291472d8a47829a430237ccc871a76038c37c8d1a948b128c2568cf894870a6476380cb172d277e2e889de9477075c14c4a3783920a62519c2011d81287e0138a138b022b1a502c7630eca1bc476d8b530b3d27f60648c7a93cb1ad4362863293bf436c133808b053120ae22e882a93b31f5c76c49d58c0a38ba4e7cdc7094636da4e2c1230c96138c263454383d614342a149c18ba228824d3c5f30f9b1b647c84275866230bc3e6827493270a6c316498d8cae40824c5d03b0f81262627d80ec930f07fc8a546838d060cba4c2c64d22d5260e28887ca914b0c0c854437f8dc60dfa15fc2bf058222924bace630c3239924b9c285157525c64b8908b05a925c624c84ad09522d0c5228b5514c2038c55982d715362b424b7c537203906de0839132825b0b0422f8fc681af04b432b8ed905ea088c18a40d181a206dc06b496b86ba0454397496981563ea4514494989ca058249ec3451f7d24ee373837c924f19ec79048d7a28616fa311c4610c463c62460c26501162522383c2ad0bfa1b448ab84610e0d22b6368915708c22c6a3f2c4fd09091e665c58cc88f2f03b44ec478f83de40ca3c3c5a90b6615ba3c2c42d22a210d2306c64d05e1161e03a815c85ab2a243c282a906c22a243068afb0b0e289c4fe827f06ca233c1b188d706ce099c2b5826500320b543c3478586ce2a243068afb0b0e289c4fe827f06ca23041b182670ad6099400c82d515560b1446145878c1a2bec544836306ca0d9c536858704e6230c460878520e21e1a3c2c36506ce23041b188c314661e143c3c2c515551e161b1836514be1274573460d95120d8c1b383610c1a27a4536858704de448a306cacd0b3b0d8c0e581d306c22c0c1a8834f21a245522c3c231050a29b22b6c575202514a6256849919711406373862c896b))) (q (q (ReplayFast.packedGroup 6 0x19a2029c08700a641327d8c6c50d6e19a405e45db80522b1a209c0870bb631342098400955b290c14c86b70d7e1f22220c2b91f61014e0438441032e014c5564fef8c3e2cb27e6c11d14b53f1e15285bb05453ec61218fb09f7f0d8436e8f9d0ac93ec614f894c92770a9449d8cf08967396c0f044b181c2006a0ddc7a10f3a1e443ca84b109661aac0dd84f89f53171487d4fa18032398a7cec63905a1175e2eb84008ef31de42824f9b82fa006a766c1c91fe9141e1b2812103c105fe00c817f1d9a141a56acad506513dae03281ed1fe635c21f6c3ed1ed53e4e26a911498e30c142dc8c711f7219243238ed321693d9e7b385d1085d3e2e18d87d69f0b1b6c28a85549eeb1b6c28f85549edf014c02781e09edb105c1f24f5d952a3d4e0c781e099c3444424b84a919c13d1e04781e09e4319347e64f1786120572789c64b09be19ba2d8c3c107ae1322003c0070b613aee00390348b1b001c2c64e71800e45ea639c00718e5271e00389c693df001c4f74a37800e28da52dc00714b5293e0038a4e828b001c0a248c1800e230271ec00722ed05ce00381729c6b001c7a94e33800e45e2673c0071ce12c5e0039184952b001c54a413f800e04fa543c007150d19c600386708c73001c31c4abf800e4252556c0071c792a9e00390989507001c71a4047800e011a148c00705211106003844094e3001c71949fd800e3aea367c0070d9d078600381e089e707a41a08ce709e527de1818ade93c31b8426d8a70914f118445349cd82d227f24dac1cd0a6f15845fd4535802e3cda003d08b0a6a001c4e6849d095a2ab229ac5350aea2fec4fb8a3d136a031454145358a6a14dc4e68aa7162e278455f4995932a1d82518c5bd0219273616c89cd1462001e8ba80069dff003482d41db83b622e277ac00d04693bc683582d09ddf15d41268f128b1316241d943138cca05441894ee58b5615ba770c561042d2bae2b182168c5717cc31548fd8a1623f24e6d0130aea2732556caeb20122ab2299c3630a661b6c33d858c9dbb14848504ed38bd617c42b74ec98bda17d472a4ec598162a32757c4d512f13a963d890c49d2718142368fea854319e415047038e06433a4c6c98d061d3a3e3708fc89cf307d40694e778da2189a022c115022e0112739c11d02b129562b885f691e744e440884d111e516c602a8a548b4f16c42d3856e9cd3060434290a7067a0caa733c0930bb609a2732c0b5003535d60df813c937311840fa8f9c8827429c20987ba92431b1435b86688dfb03ec26881171aea0daa022c6fd0089008601089b88b1b16348a7401380262482731c01320c91e1e00987868ef3004c3bc43ed80260fb20bdc01302f51136009844c9cbb004c80d4e5b8026408a2d2c0130b49395e009915a9cab004c8b64173802605ca729c0131cb93936009909a9c8f004c7d84a2d802628b2535c01314d5161600985849c7f004c8014e3d80263b72307c0130c1d2c7e0098b1e9c6b004c81b47cf80261f3a719c0131e2d38c60098efe824b004c092411d8026047200dc013003515be009856e9c5708048a34e2789aa38aa672c6df19c9383628187849a8b1afc31941d583a6075269dc4d51a89322e0f98d3a98f707ac63d44b58942322a0fbc1f7096936c61608fa09af302cc778487789be45a239ec8770e7929be36a90388fcb1b8c537463b8c761f926bbc67921d1261e17c89869ae307cc8b04d6f8c8e285251fc003147d2a660018a9895c7000c57149cb8006272a59dc00316752cd60018b34955f000c5574a118006284259fc003167d2c660018b18965f000c5974b0580062c12599c003166535b60098f849ad707ac7ba4d4583ca3e4a39ec5d50e790cce199907c9a8702d480744f383d213ca10ecfa5043934ee154837280ef055403b4acf80062b3a698c77721bd34be1828b389a5b07fc7a34d2b8d6e409268cc123230d340e8b8834e9a0302ac7e2412d83e604b2676c4710f15339e391875506d533962db8ee0999319e434d4cb983e213542a24c9b8daa0aec7e24b5782ea2d5c196863d0d660b4417b8a068fdb156c3f64c998d8a1adc3334c978dbe049a645c4a30926391a38ec1ef0e3a28e2643c2ad175931f636f90d48fcf1b543f34b618c8a2d8263dc5111e4931c636f85b90cd1319e2de825898771afc34d4c378c0e11cc89e4c358c9a30ae37084e5221530a601186f497f3389c24c8e3097471af434d4b8b98d212646384b6383d61444430879f0e463c925b0c47b1ff92d7636e8fe88fcf1f9c81c4b5b83e23b925abc347168522b60fa88ac96ab07d47cd4b538dc215525a8c2bd0f9504b62fd812c80f3128c03c4b4d894636e25a4c34906fd2d163708c3a830f07a40b4818683ab07543674b4382ea0c9a59cc6e306f92cae2bf898a8deb1bd403345838d7a1acc33540458b06011258ec66916371af434c4b0b8a4a10ca57dc26b14eb0d1c53a46b983da019435c492b85a624aa574c1fb213d24ae0ff82f9024224ac1784ae7822e134c7fd4adf83f60d347a34ad18bf63eb22b2c6dd0692447c7a540138aca004c10b462b8dbe18aa566ce331c6a12547144ab7824613842624ab388e213943c54aab84024402551c45921b12a260e781c7035929f672c84991c951a8605b86a094eb39e47c54a6f85f60df2536c2fb0c9a0bc40e38efc94c3) (ReplayFast.packedGroup 6 0x81416c8de104fe313a5a0cb4117f52ea6603827f191d09f6017824b04fa085a558cab10ef52a9e5538f44974f304424c8c168d271a4c367429f974e09fc14f4ba79e6a2dc22a5cb9319fa33ac5958ce8840b303413f8cd0833f067c2a5820496ff423c85c4b79895612b47004b75895233321f9c57921122dd2097c12f0af2021410b800f16ea2de43488b7d1f620fcc77d4b7d84920c1405e829496f302142bc8217001e2dd45cb829703922dde84f897296eb3ebc1a490da84e331541388d5896db357c1388c5a8e7b12b42558e4a825f40b48688085160615e41b3812f1f62096411382232116085c008873d052e07440e48b6d03561a542fb8351228215ac1688ad496db0d3c1ab86911f3a45c239ecfb1010a2c0c7d789590f3104be8688085160615e41248b792116085c006800f00220e3c8788309056e358c345869501f633840d9812f05260cbc0e490c8825f1a4434583670ba2436c72a8ab30696199c367820509be04bc39e46558caa19442b74b6b86ce098418f811d03c12d7e1eb8d688e9f0ae43a74b418ac22882566c28b04c23f324efc9df05292ab62e8856e926f0ae449b4aa58d2a0d5a521c1d703a225641cd80ef1ad925ce15c899e92bf0c7c04790da92b30d9c34885ed0bea38cc2b7495385721ff2411c68b0d221b3a3e4c65f0cc61b3a13ec0cb053109ee1218ac684df022c05c42359caa19a2060c14302960782042c0851e4e0844774810d0af22562059c37b06fa07248084085818202cc61982351f8e09ec059808512a508d613d80c10166021411a8575202606c41378c5c846b09ec06080b3010a08d462e427b81662fec868856104f607346b0427b810a02cc5fd8a770aea434484580c1186608ec141889304f609f46fb8d171bda160430c8b5e84f709ec1eb877b8cda0e3a11ac2351f620a6214fccd117b204d470c427b9c3e347c7028d1d165902ce060808504aa094c05989590af22c0c10b81b1001e09bc83f827a84df08d42928a428167422c1298255018208ec0428bfb21a2157c2b080cb04de28840e681750506418c14c81c901660a7c0d6841f07c20f9c1d984b90ef609746448b6b129a351a3bdc27d0f921dec6028bf117ee2cb23bdc2b9129a1dea3e4c2db191d0a7e5fd803304aa422c12990d104de02140658561039a398c14180870476469c071829f0f920ae45668581129a3adc5638bda8f93348424c8d26853f422c13e829f05721dec2c0894d1d6e2b1c5f8477b8ef61264730429f9a6a126469f40c1810a030414f857504aa16f41bd837d017a07140e381c90d6a1acc14c82f317f6085c007801110462a94134832b0ad60b4214fc0c1010a0a7c3e4895384b200bc10b857918b91f2604282f7060a094c05e895912be09ee13d89531bea1f2413884411acd257e2bc82170022003c4ef907f1f7e25cc3738fae92b302145bf895e853f00cc76190d104de094c6b0426f810a09bc67f829f0882359c1398e3884df09bc13e8d051af611045d440c1810a03042ba82550b7616ac2de80bd1f8e0ad414c829503a23174809908b017a17447d789df0ade3d2c31f8798853f2f9c1398ba68183021414f802f04a6085c2bc8c5d0182224c504429f84760a7c6f7829f010a0ad44ac808508e62dd44afcc2512be34dc3e4495f97ce09fc5b94959a1160a7c3178085056a0a0c5ba8b76856b00cc708429f856a0a7a3e4c44118c909ee137827b184230e42208b6c853f0a8c2f9829e856b15e48458085056a37cc3e782950ad21adc35f80bd172e1f2461842b58af2085c00790db05064344845808516822ddc20e8471080e11cc042828316ee3ebc33d8aad03a2141415a82b910d2257c4ac809b0a1a318a5bbcd3918a62daa48cc91918c12dae5f28bdb1fde2f725a0c579042e0074868908b010a09ec5ba847316d62d04066844118ed2dae61380cd16d52dd615a8c0096832df45ba8b770b022d025bfc27d04f62dfc63f8441185933fe67f82731a513096612827f1a51176e2c085da98a72464629495399fe09c461240c192a603026facba704e22dca5a0c61f158d02160428a4d849a043249dc9212169246606480c517b908d60e881c9160606a2042c085123237d4678893b054a3f445a08501046a00545264df5923202146fa8e0f201f181c7f0c473200d383e707918b06f60df40e486b7052e31747d7c57921f1383e7e88b410e56083c108800d001e157c2b089f50aca09aa6fcc55f046d37d648c8cbd1f323f4448cc0850492246462e4d3784fe34da6abc4eb0cd9314e0668c609233092c12480851232314c0628bc692332c0c12480851231300615c8c00923309ec16d8c0c853f0ad414f891898bb37e413e827b18b930c61f083e709be0872411cd5704de09ec61840859e4e09244118bfb010a30cc44982a2810b2fec2b081cd0ac6157c01982190462028c449801500320214504837d06f61ad435981c71fc21f4a6f7cf990545208e86882491bde106c20f88231bda12a46fa482384fa08641188d610516014c16d8cd0856f208c15b8fae9bdf09241258e0f1bde03345e34e0fa1a20924125827d1c1e03345ec48238572208a6fccc5304fe37e26abcc5304e2355a507c2491e4d08d61248235141e157c84450098dae1a62801c0cb17f53ff670e84ab19a11e6e3cd8ff5a1ce1ce27f9c6bd0d66)) (q (ReplayFast.packedGroup 6 0x68456581fb1df61ad412c822904560d84019809f024a1f4c3eb8ee3138e261c05e8383075e0f9a026c23705d2021400e8cf10af602f40198ee305ee0964114822b06c23b0c4df804d0032108420f8bfb0ac6032c1aa82d30dba122424187d281970d8406586b306f20c42065c3611df6071c3fc86cf05da0cba026c23705d200746788085137e2fec06590d101122b2c215808300663b0c17b838306c205fc36e822d1fd22cac4a98657192633042768273009905fe00e823705d233c44df808301122fec0658eb315960bdc12c8229070608ac1f083e707663b6425c817f0a4d0c4671a8a63065d0ba600e8cf1046e2fec2af82e3060a2ba463390c7137d0b8e00e8d5a8563006405c4237803a2822117c2ed05ce0962116c68d0d2503be62c827f1c31007618880ef201e03bc11b801d017a0bec7d8401d846e03bc116822f010a1b741588fa5003a0a5414b81d10392075c0578efb05d20a4434686790bae3c9c01d8432845f1b741588367010a1a2c79080bd052a0a5c36781c905d23bea116c01d0e5503be00e89a70c0e08b436f80ef0c6508b600e89a714760ac44d38fa703ae072411b8df3045e181c116808514a21d3c1a8835702e63d44171857c94a3181c1b3895f8bd21b642f7868b12631954367474f803a269c1588fa703ae08dc6f9822f010a0c541a8874f0ff31af418e82f08e9f3b4c164c35105922b5211bc2b1003a0844107855f0196003411b82948623007477442b194a20ac4506801d0e9e02f42808930856329443a782b10af602f42808a5105620c442bdc6e31e410c4600e8930856329444af874f003a021415886e31f221cac1a4820f0422003c5a742b1817a14042bd82b1062115ee78d872a86231fe4188857b041e03d401b8204944b28941f04a51803a269c3a78a3b81de18ba512c3e709be38ba4fdc6d7162d269e00e821e92df083c108800d1bf1257e00e8f268e9f1d3c00e85f504211d3e7d7900f0e9d24de0b0841d14491fe615c88028e9f007410f85f1042103be2398cbc803b03bc3038fe1003919fe021857f1e1900760778f9901de007404285f306a1183e2568ce08ba707240e89016803b03bc00e8f988afb2b542398b1e803b03bc00e8df30446089c7d381d10af22c0c124855d065e06cc84587988abb173433f856e859725bc329856e803b0074077802f1126085a138c56b04d5098e1d68596803b03bc80780ef134e03bc7cc808504c615e4581895f21160d5c868821703f20034008801d03561074208845304e10ad65c480cd018a2e2a138c08506ae07e41418131047625f42b4857d044e29445c4855d1911098e0778c3701de3e64077808506a20c6c1318271160643442398f311bbe0b64663427184920c3c7638a3b03ae15e417a86b51f2104be372917281df03bc16582b5161603bc16582b5025e183c1c785d30e9e09c4766831f056d09c68458085034a09c42548b6c8e9f02bc0e4808500662fec0d381a113f60adc07d8ffd0d0b09cc649460f81de0b2c0978249052a032c05e900320260c2415b80fb08832ac413f8440859700bc1258a5305290ad6077812f056a2df4165909f0392174e49082968597021405e829703a207240578efb137e1acc36e8355065e0b2c766803713ad0b2e5948ba8856b422c0778367010a0d3c1ab867b056a41047d8829703a20cbc0d9838f0dae3e740708798856b02141ab834f0cf6422c0778fa5025e0cc4124829505260ad435b80cb017a183c74280af061235bc15b8697099a37ac28c85090e9e174c5a587f9085e2a8c49b427d85960cbc342848481df03bc13e8b0b95d23c6c4b9427d81de02145858b6904b200bc13e8b5f03920d245bb4b6981de092c0978b6904fe2dac6028a0d12a603145c94b6981de092c7a4908b025e08ec6038a0d12a6041c60e8c1f16d2304430c8be2980f2dac602c0ef1e922c2c0978ba91fd21b744b94ba992a608125b5c0ef05160d9c01b8b2b820e07fc54a4b0b81de092418182b3025e2c2c13f8f49020e254c220477b86ce1634785444197521dec2208b92961704bc07782b304920c0c0838f4912a62ac65588ba8959b30745b48c13165630423bdcc1d04fe33f2077c12f010a422c3bd80ef069631345a08b0a81df2dac077808506a242ec130808506362dac3bd80ef025e08945668e3f00662fc25b5cbf701dd1dee077812f010a0d3c7a4831b17ee2dac12c877b029e2fc25b5c12f01de2fdc042834f06363d245b5803717e12dae145812f01de2fdc042834f06363d245b5877b02962fc25fbc309071d03be845812f010a03bc6b1834b189a2fdc5fd8b0a97ef02141a58c4d0ac228845854b5f842e15840658fa104d52ac65b4844118391ece27d90b8864342e45af431f81f60812077d08b025e02141a783570636098c18f832101de0034008802f041a2ac412c906314760c3c5fb87b2947743c432a80bd14760bd25fbc367061e1f2472a828f0c1e2864320819f18ae0782558cf49010a0d3c18d8bf681df3d24042834f06420c7c18d8357211604bc5fb906301de094c3bd8ab107ae300685c8519086903be10b80cb17ee0a640eb8e63002e418c2b1855f010a0d5c845812f04b2041c0778c010f660c3c06b8f0b07c51ece50a87b307c530061b387c9061e0bd406b848909da12148798b9a97ef04bc124810717e3) (ReplayFast.packedGroup 6 0x3941694b7d945a113a5bbc4a300552db68478784914f15ac453497b88be3402074c0e908c2117c4bd4ad1805a066c0c98eba88b7137c8a941a988b62b42026c04d03512dae600842e9337114c7c3482b88c220aa4bfc617196506560ce819503c11e5e3cb84ec81d3266c22e897e81cb0394074460f8c1e12ac6704b6993fa04225afcc9f05b235f2334c6d70cd1216636e885889f713ec8994b57890e1f1a27dc4fb0f8d2d3e27d8486804b0094014802718112cae15a8a4f8536293a58fc9fb06152c2e601897095df1b5c34d493186ca24c249dc5670ac224ea566cd9f1b2a185c6ce4acb9026134447a4ac98d7a1acc3334abd994212b46d04ab19b560a0462347b3885e1ecc21a4aa3993e12b46c7449b8936365a547ca8f1b7612a46ea42658dae0992547c4a3094236f2453c5630bed21c6438845d10e9207640e845f114d00966218025194529c668382d91901120e2418d7e94c7302c2ca821c94a732c416c8d8880a7434c0294a5183e2389a0b9c1f902e525ce0f28972948700746a947d3867e449a1f9c3f30fa51cf6253873c932700744c94a3b9cae457a504c01d177d276622f8fe2823f047c6bc49a78636158c2b08fcb04d501b6039806d003501fe104807e92e7045c8b74953868e2d5a271c4e315dd2536120894c8537007414d42bb85761f9a015c953094e00aa4a9ce4b0956338a49dc56b1ecd24ce0b3907885e3049417840e981d20782486cb9922610cce19989468c1f183c7bb8ce082bf346409184e3078e057a47bc5b912761b642f785e904692376816825886f31b6410c823106f10b2e16586ce8fa71f4c474404d82ee013231cc67b0c71216633c86ce8ff31f9c48041d591a204ea026c1d303aa05d402647d3868221523ccc4ad093a38923a7c81501ee214a395c901099e23da37ecd0306ad194e0f786fc84c7194c131417d812a396c0be83528d2732a416c8d848747352c6ca8d091b260e8c6c8405580aa048c1d9468d8d6a2a3a343c211041e157c77a43a38b92020421c8abd07451a1661f8d9f0502363213ac275003a3554617437984560de231cc6d90d3115f600e8c4b0502376a241c2d919410fce19f834510d90de62f485ef1c6224c2171cd4f188609e46e040ef803a352c6cf8279187d007600e8482810b0f541e7842c803b0b8c00e824d010a16f405e82951ab50216077808516060074126917505c615c44f485d121f20fcc348868b14122a1c2b785bd017a256414c863914861e6218fc5cf1d650b8e00e829f8b760432102c5bb1e11023e04788dc81df0074086801d0b7a03bc10284e7053d0ade7668298853f007412a8205003a15d451e8273a0260572102c27306f203bc05e8205003a0934831829507aa0f3c21784350a2642e2139c0ef003a09cc12a838284e70de417182b7003a45d42ba8a3d20260a7a077c01d04aa02f4102801d010a15d451e824d20260a6414a81c903ae02bc76682731df61ad42be80ef0d0a0d1c18f4685803a15d4845826b0ace15ac1ea8f66863f081400e8a3d049a15f41718575202602f414c8ecd175103be04280ef1062131c7c58bf084e7007451e85752026081405e824d05323b3417182b7063e007451e8684840b1a1c17182a304e6283400e85b3060a2ba480982048d0f09cc00e85b317f509ce1718d5a840b09cc1024685849a15f653b8bfa8a9713043674483821a0072220c57101950fe636286b70cd50de6817801c8623286453842ed8d92076426442e38b760072132ce550ccd032e4f785f6809b27bc343401d809a007418880cb04ca12fc152862f0a020f5c159859e84cb0c447cc804d00ea032c188801d14122ba4182827305da032c026801d14120c14574807500e60c441398264819702f418880cb05c60cbe36c862c84cb02144d882650d0a3342065c3111f32007406542659d86021c1a38264862340b402642c98dc63c4a15ac5f50bda1952026c04d1f323f4402682b508e61b9c3198c7101790ad602685f305690ae67198f44856b02141a8801d0af2085c007907f001a422c02682b504b211cc11b83e115aa165473d8ed2856b0924042835106ae00742bc8217001e41fc0068b032116434402685eb08e62b6c11b83e107ce2b5415c80bd0c661ad415a8ac9059215bc1d684ec856b06cc15a42b9a27a181451242b5809a11cc15a427f87f23aca117c22f1f3908de3598d4482ff0994133800f1dc1032e15c8932809b08dc026801d19e22ba4171404d803a33c4026823706c2032c36e8fe904e605fc17b827f05db041c10242e993b23b2a13fc0850bea17b43458fb1126105fe11b80cb009a007467882ed21161b747f48273047605fc12c90d704fd05fe11b80850196013400e8cf105da422c36e8fe904e60d841ba83050492440405e844105d211940bf4273857209ca174c3e107ce10d4174822c85db08dc06586dd003a33c42fa85ed05c60c1411a42e9897a13b2139cf5501ea2162065c237019615ec17140cba1160074678823b009a08dc065827312e628344a9827f820e152c13f8acc84e700746788237228609cc18282e284e709642bc890c82ff00dc63981031dfe0ac2065c01d19e208dc86b8259060a356a026c01d046e0ba40428cf100663b8c17b825904520d8402681fb013e04944e38465046e0ba400e8cf105ee021402683470af6))))) (q (q (q (ReplayFast.packedGroup 6 0x440438f489781d22ca2360c6c113350eae1d58d2090e30df41bd86b721611c7e88488968b57007446682ad120d0ea65d18b96866b21c42308c7685cf0a644ef81d11e9508a68a188a70025035e19d888081433f4406b8f1f2116035c26c8471066a2454050851f1fa617b42fa8ba3131e1b6c6648523038e24c433d86751c6208ac85182d3003231541d440a19606434406b84710142087621681718b9e41ca050c0d709b20cd448a88a70142450c238854907e640b412a8faf07c2087415182e6814307f42908fc919fe2a240d686b5014205c40ba8e5b05a608a417a433588e20cd428f8fd317461b6c66485230396307c2cbc1070c1d0cd65818faf0b2e34fc82083348b2f434467f40d79606035a1d4c5ab0f0a0ea41f0824f0b2d0cb619f8339128d098e2e78a5481af422c06b832d15c21c7c2fa8ba30dba1a6c71885ab09da0924131471f95c21c7c22c857915eb2fec57a471f81ae0cb44538ae105ee1c7c21081b12266183c00e81b304923ebc1498ba7165614444814b2b803a2104156885095c313b420e80d7065a0d8457085ed0bea1a3c6398a4f1ad12b8617b841d114e1c7c816825507c20e9c074471f983615e4778432d81ae0d8438f918b06fa0dec35a86b3038a071c0e488a7228615e410b8bfb205a3ebc00985f7001a004419685cf05a602147c6471f89da107420880d70af2085c008918b06f630cc45385271f5e0724570871f05a603a460d40d781ae0c8e1c7913281af359c18784ed0cae0d946bc829b05462cac06b82230dd60a5419189de9af3359c20e84ed1ad340b412a83e109721f1a173c36509060b9c6004d67871e34a219ac579042e00444538faf066a17da6b1c41d085240b41104d619ac20d141a088e29ac3213c19f886696f703340648b7a899703742654d5f987e2eb40638d949ab7211c42781f710a135662e88f732015202640487e71021355614d82950545354e87a88fe9a8f0c0c6964335861e0b446ee8ebd0669332636d851519910a3e14790e08a3b14742454d45a1ca3a240908a5a9a7f3d3c6944d398d6a31ca5f6c3bf08ad15762ae832c965339fc5948ff897d72fac5f64d37979234d624c8bd0952b00dc54a4d2b9b1a0b5c6be4d299b1a0b6c64f4c41889e114435b8c409a4f0d9417389ee995f0904640458f88a6302c2c74bbb9776031c624449d9b9e127465749f599ee127472c49e38022278c2b489f49a4332cc22a427f803632cc13f4d1f80ea2c425a6c4931699345e0e48ec09a270ddc3754d05889210b2681c6e11ee12db61ea83c316d932ee4cf845f130131060e4855685270a4c6958294923324646204cb789da43dc1874797861e1e5c4c64c759ada0a4a60dccb719ae0b646f244af895e26725c7cb8f195d2fd616b8d12974f2e9c66d82d719752e9e16d82d91bcd1f566e48c75018a2fd2158c7d5152a0ac408544fd9c6613f25c7cb8f018a306a5c4cb89018a2e9a670cbaf1b5e342c1208ce099ff14840d84cfd9b72125c6de499b93360f822c7c451089e02d42c74cf1861a13ac1854ceb89723e1a44ac81b00ca225265bc2d705b632da4c6c98d09d933866d78baf1b4218d46854bab97060b645d54c6199c23182377c6ef0471123e2478db899d3152c084812501c20bd2670c36106c60cca431c39d14510cce43183329297117c4a5482f905e20a265ec6d1133d32ce0588e649877013c22a4ba38d6e30ea4c7c6b5174524fe49f8645131d322663984c68df305040f0463d8336064c0f0454b801e1be227ecf5b09fa152c6444325a0e23a2431e909281cb078419280e494c319e45304c8f88be2542644ce331e9929f62548c88896b29f425a4c89892e3922638ce4f0932397a5f5c4a9092e2faa53ec4a1095231c225ac4b514f931fe33d8e7098ef21c422f886e98e71af436286c9059531c624b8e44984b38fc7a845e3984a178a635c1a509111bd601180410de92e9e5d384ad18d5319e239822118ce0a7c12c8f9698cf11cc14f862e98c7020c0604c61936e2a1406289f898bb048c71e4c5b9c621a625b9c00703c2022c00d4919923203240668b72988331046d380c7175d195632a8fd898af022c7a34c55802237a2629c0a1013e0472627c143187338d4826482d8c9620b25f8c4bd17e130de7688c5898630a6c31845a58b4a3572617c6df1d5130b644587e7110504ae427845d109101660958058984300746104b5996b203142568b8c984f30240638ca8984332cc648827918112de6610888a80b302d402c4b7596f22dd4660432386461b3a612cedf072d2f7e24c8bde984311744424ac78cf60d3a3f6c3970fda2b1a03cc0791dd5307e7198484983b1b9423b8fd68d0b00743424593821a164c01d8c1788e20f9a609c407081a0f7a608d04d003239ba603c1c91f3d301602a83de8b27164c692815c84433cc41108d94980719541794c018af2032a5f8c6cf0b1a19625f1c01d1b8236841408c42977f328c5d4c2d91b012e662f6856e95bf128c6f647ff83de44122c9c5930ffe44645d447ff8b262e6479382111a4a2efc2bc801d0ffe2b7c41280ef16be0cfc4d38d8c8fff00743ff8c3e977f164c41a4ba9828e08425ccc01d1a4a3cba5c9c2b5104518d62c0898a8b27043433644c5803a0cfc7b444c39d963a3426184c50b2618d25c5c5fd1f5927ce04d89f281cb) (q (ReplayFast.packedGroup 6 0x3d34073815a8dd7093412b8c6680a70a2c029411d823a1baa1d5c143020203fc0fc86eb002a022c0b983aa8dd709ac1348d6d14b51ba684581528d8f108c1d44239a1ae30ec11c4375803a1b1a0cfc375033d1b7e1e481528d8f296441b46c18832054a35ed11b09d91a668978dc08d23149434f46839d063cec4604125824a0c3a331c6d7166231fc8044637899a446431b88f28a6714cc331425184a2259a331c4d907650b2e348868b059519663fc88e68c6f192c50a42ab803a0aac42344bb89762a9a2ebc32b0d7a2b247da45918542175c34b44c18982164431b86588c83064437c426d83a209b4871425d84ba1d0a307c0e32195174e36d86988b9b36f472786191ca1155e6588caf17050fc603e83f08a4715b476642ab8556214227fc9030a22215225ec2cd059e12e60088aea889337c424c8dec8673015c00d40d78672035c41b43ab828627f40608f9b11810c8e34b8ac70d3d0b962888d6a85731f9c423425192120d0c43d4237a14e3134135868109fd07766f182d919a5033e0df80ce831b094c7e841539fa2094c026c153031a3f4402685bd07c20f9c32f84df060a08dc2bc8b0317f6085c006801103ba1a542ce88231a0a28920eecaef0c1e1a2436387c682a701340c68fd10b7a0f9c331865f09be0f8411b91430af2085c2fb8b97019600342e781dd219901367e8818d15c201340c682371fa21364273887102a6245415c85230db61a2c34a834f0aae071c12883e106ca16342bc8bfb042e10b400685ed07661124498425184a217b415a87bf07550ae60268237031a3f4426c84e710e2054c1ab8f710d660d440ba81fd0a42450c48a82b90b6a295487c85cf0d06305419e860e85730d441ab817506ca0f8400383b3210e0ae483f8ad505ca174c55f42b98446418a0a9d0590dd21a5436f404d831a3f4457084b902a213847e8804d06461a540a98237057244ca25cc32302a601347e8830f06ca13b432b882309720f0c1288cb70b0912e611b804d06461a443458153061e13b432b82e7031a0f8425c84b596061f1a191c153046e3f4425a84e102a2095402682371fa212d417e84bd0bea085c19180110a322d5a25ec18d07c208dc7e8829b05720a8c34484110d1e0d9c3bd858d0d81054e026818d1fa23c6c0a99053097a09541f044bd86c212f425c8a4e82a73f4418184ec809b06347e88ae10ee201341a88363046e1bac0c68fd102a60bf42e641538ee208dc37585790c81013611b87710dd6450c453818d1fa212d417e84e102a6054432c88a70af22fec2e68b97009a31823b8c237031a3f441b082f7060621c468985cd914e15e412a85f7172e17341f046dfa286229c1b082f70cb23002320c23721f217dc8a08640859717b416542e785360a8c1b386ce831b3f440c682e70b7a2e640c682e71fa208dc20e86df0ebf2c0c89946df860a0a6c15186c70cf609244ef46c785360a8c1b387c885cf2c0c11b841d1fa21b1c18182e71fb644cc14d8f2d05450b9e0c68237083a1b1c7e8830309c2054415c841d22650ae614d82a30c1e0cf41b385790492085c17380110d220ae2363c771031a107436f81071e361b1c54746df883a1b7c36391328dbf063411b841d1fa20d843af84b50d161a442bc86de8ebf11c43b8883112e23f4411b84b5031a1a2c348857904aa085c1f1800d0b1a1d7a3b8c47109da06347e88237096a1a2c348841d0af22c0c2ce86df8bda0b2c14d91328d8f08dc1518367053606347e8894717260c3a2b4c01d209e24120c6c41d031a15a2320c2371fa2251c1878d2715b115a611b88a71fa215e41248faf16061f3c1bbc2a3226506367e88303046e0c14438837706c2107420385791606085c8a08b970022063451b860e875b302416c8c3c86531dc4230894a846f3f4411b86df1d2616ec23988932242226451242379fa216ec23983e107ce224c5fd8b03046e0ca425c864086532c0c19e8640846f3f442dd847307c20f9c3638893042e00345d38011001e2fec581823713ca17cc41c83ad200e15a4831907f0c822b64194848715ca0ccc48c456987ce13b44be85691e8a19065c487c6875b0eb425c86411da52e666b78a150c9217d45cc4aef94c2121c28c8aee949f1f1c527860e8ef71dec14c4c15936243742164bf1803a40024eac09b10f520e653584b913a917362e68bf113dd0ce61a2833910712eee1208d0e870f0e141c38e3a80d701ac739425f88ee097a5bdc0c518291f563ea8b7b17752e9e09784d913a92dde08490c109952d6624c8dce84df0a2c1374b298b120f7a53eca7d18e124de2de866c801308fc0044859899a2dda075c33d01d50cb61968878816b02d4818482d8dc220b22eac36110b102461a48090851f1754147417d802a05f2117c6b5045d09f60188f5c81d703ac13e427b804609ea438cfd1211612d62bc88710142251c49b8a8f003a446425a825321a2404c5ac802a896b15e48c5837b1652229c2fb9141038a173c282848509692ca62bc918b06f60df445385f7228207140e386b50b9e131c282906b0915251e438857920260c8a44bd0c109690eae2b88ee484ff18441d5827e90e30284208841d08462b844a3918b02c230cc438889695c3095412983e6928f028420e84230af21044809902d07ce09541268d29003a0a6c151845305320a547fc81c91f5e) (ReplayFast.packedGroup 6 0x15b484580970f5a38fc00383e28f5b30440d187ac88d700c42358c55021511ae23581a3099a1eb684584958062225a235c09f032e13342b68f272116025c71f8c5308d609f402883e2891f12542478dba8c63342c5d780410c61125624a849f1b991d266d48dab09223682318cbaf185236822c4c1a30d3d0c9e7d28075123a3e1c2c4825884f7008c13d43138e920c9a0e9c30f062a09246744097812e1df44d0831306ce0d840e982a314fe0b5c54241d3812e1df44d081d286271b3435d8a57204e1b3435d85bb06261c54318823104320f646334313846208641b2836107b60c4c63341d3944e074c1b081a10df908ce1198b648ef723f4481477184823ad44f5474986c607140e881751529195611586548cc312546cb465b9506394a192c175064a0c9a147c44f051e1142220c6610cb6110239bceaf10511c6e26a8b628c53045c0f2850f058a03dc31447158b761c1601d8153147a164a380c2831ccd1bae0a58c4e8d4b03fc62a455b84aa3c3a13dc619003a09ec2ad85e28ce3007456246398dba1b6410f462b806e430230dc6d70b5216cc62d461197da3aca303c6b5163517be12a86ea8b7328842dc45d3861e391c18a45b9811e06aa2a2cadb0545137667e84a916b106f67f986968313433c80f89aa817f06f405f818888d701a471f443b8ac6157c3f7438b87161c0215cc69f0bb24562095c12b05710b160b48faa85770a6c85a82a28233181c5cb409d82321fdc04e884f0402440442a4265840213747ba409d8a761dc413284cf10a6212c42a81190fee2714325809d0dae28ec58b86cf0366210c1b08363108e21143e9834f058a2aa2132c85504ca20dc15d884710a6046450687f684cb04643fb843b10a242dc42387e702321fdc21d8851216e211c04e82a910820994429443b90a6185429d8d5b02321fdc0fa8c790f3a1d243ca87a90eba10ec42187a10e8a02741bf833110aa0d244228ed5109a17543258999109510ee36881190fee10ec506884705820fcc1b6443b82321fdc7c1809d13f619ec33c8845109a03b42858673138a212a08cc11910a90af62db8c2e8233046442784d5057a10ec42382bb106e356c15e8119109e135421d884714de1ea43ae86d5013a214c1328c8b108109962dc8367216a23dc2f485ef04ca1f2454b867b0fa510ee04e843b106e11ac2dd8fe088d710ec41b82bd0232213c26a81f110a21b448ab879d0f461d0438787ab0a8a210c8218841165611ac2fe90770f861c1c78e89eb0b8e297439b45458232213c26a84b7a2ae1e8438c811514a111ae4208b2b1e6510ee15e80650232213c26a81f1087621448ab87a10f461c643878d750d7110ee429809d0c550af608c877a827b0af41b9411990a611ac08c84e5096d04662358119027a10ec425809d0a8a0c14423865306620fcc3e986390bd217bc72a86708a8b11ac2a28119027a210405481ed0dc210ec42584d1013a20dc0328fd50e361c3c8ae80d48a8b19942db84b7823204f421d884b09a2045c42884b7060a211c07d871c896f20dc0328ee9177111ae2728455926e0dd67748592827b210459582a917e21eb44234119827a1154423843b1096214c37084e50b7a0dd417f884308d612dc42881190ffe1d5c3a29061058626645648667108a15142e983310ca5174e3e285d31caa15dc02645458876212c429813d08aa12dc08c884707e6194a25bc477230511ae423809d00b6093c097906310a2046442486d312f50dd642984e50876212c09880fb020e1344665413d906e019422a884706ea07bc21d884b022e11ac7b5813d10a21c5438c84770f1a1d5c1b986a5096e214c1ce84e50b6e0f7412f8423183911ae21d84d11095115688188528877214c04e86e10c9610ec1b386cf1476215221dc43b10a2214c04e82b91092117c2fd80ab0a6207b432587df10822cac1af8455108e1b4c8b1883718560bfc6458b091a023a8c73588430eb6017403085c7022a1d440e18a2900fe3a9222ac4db20b910ee52f88528573136423583a7054e345c22a411990a20b04423409d8d8a046404e885110a613ac63e409d8c2a02720efc4e7146504663fb81190d8a214c04e84e518f902764298851013a214c35b86c503be13ac33341df90a61fdc7888118813b077c3fb811905722124095809c85731fdc2de88370232019427285991b62417442341df89d6462208cc119109d027642586050c2221440ef884f08c2214c42886d1108207d404e87f7211a20dc77c84cf0a890276269809c83bf214c42586b703be1fdc08b846b0c0a21444a4884709a23dac8878836825711ac1d3861a823314ec08c88510256215208cc4d5013b07c4368829b0bf21f7c3ee846122ae3eb43ce87a30f521d043bf870f0f56189c15c8119108218444248ff7087628a4814806100fa4314382809c823311840f8852b06be02a43e18f1d1cf2035402085810b8e007c03d85a10f623a6c376807f20f6046439742b98f461c3c14d80651df23a1c4208611109104ae42784d503e20a6c302812b109202ac42982b9106e019406a870f0f46235429f42b9853616e47dc82b88c371adc36284d90c351efe49b85928ef7213c3b8c46110a204ac3028459192e214a167c2690df90b3645c86d1117509c659483e680330b34167801904e11d0e00c907e8df32f045dc40e79e8a))) (q (q (ReplayFast.packedGroup 6 0x8ec147823f00762e72147c23b00762fba0c5c18b047600ec795828f0316243401b84a3093239b403b8bbb1ba1062e11d803b1762062c147c4ad0aad085614085e4831708ec486803b006e2ec424c8fa3176e01de0a890c08097092421d821480133f942a54005a11e399c14740018002422c6694001872a0b9c5c3800100960c2c004824b194200141ee8077197d00260048c0f05ce2e1c1eb8cd9093e107c66d4009861633740c58cdf194218641738b87078233542bf8b1521d61d8a000cca10316337c1858cdd0c32321411f8001192a2fcc3d88eab1d360022000c30b19ba328464285810316337c30c823f17e62cdc50987b10f6a303c0008e9b1db6290470a8283061b17040e6430b85ce28f45c342e78316337c65082e704f63372173cca105ce031460742e78066156c65f418b831632841738cd7084e032460742e78832062e0a98cbe8143039405040cf83ce062c39287270e321c3c067813885ab20f404d888c854b1614490427d8b021dc2119c24d1e1108c615680a91cf1076607e87f4839701f42e2905082b31e3c51c415788e244fa072d08b01ca2a0415980e50462055c2c082d5135e09044c540e582b2055c2cc86c30d9a1aec364836105ce18b421080e482b30d9c0ac89e90d9a1aec0ab85990c5a0d84151415982b21aec1b086c90d860b9a0acc159039608cc00e81570b32076435d86c901ca01d423b85b107ae19bc585423386ce0d8415241cb82ae1664118821906ce0d8412c8c67036905660ab82d5056605644d6827b02a629ea0acc231050a05640ab859906ce0d8418582a513f2094c06289b682b300741b1836706c2448a0abc2d502ae0c342468a79144e2874013801d13d22d9411987d082af055c0e58ad302b22ad20e5c23102ae0c34142801d0d860d8c35d836706c2230c0e588c50d36149413e430d88d62a7a0e5c23106ce317a0abc23104320c341b2846d0aea05640ab85ef1f82319a0abc15903b2072c1b38361036a095c0ab881901f628ba246c36706c23f1a236c30d08d72a040acc25502b10d962b6830d953e0c2e36186cd0d761b241b0859d0c5a0b9a0acc1d903960d941b09027147a0c2c186866502b10086020846b004101de017807688d71bfc20a44678986298a20ac2411d31104e1208a1287570a046bf411d895604721ccc465211d09fe232827e870f3134733839316fd09de650827719210a262fe8288870332b41cc83378946328a192c489142909f619b809c812f025c13e41ef812e1baa09ec1ef02790b1628782c4864316f415342378b7608da176c46d19c90bae1a4892684df013c137419787120e1a018c0310146065c04b8f5282fb003c0be422f8d8a08ba168c09718710a9e1848d5684d318147be84e10a5a0e9c80a82a705da0fdc62e8d391da616b434640a198ae09a2043c0871f3242dc2d68210810f42dc7e840858b6a3b92026c6db05d6139423881df009a1a2c050404d8a3e11c482c86db1ffe01341a7869a809b11c436d81df010a17d47ff89e9010e103402683e10b1a2ab4168863f064238ca168c6db08e2021c206851f03be3ffc2cb40878a3e11c41758085010e422c21640879ffe42140438bc318a2114c29983e0810b147c7ff82eb079e054c1688f4901090b462fa89e90db611c428f83cf05a219ec5438aad220207140ef83c309b23ffc7338093082a119c5b68e0d1cd2256431f83218536041c5af42eb99da3eba168c9c1223908ae73d856f04560b42149cfe71e4508de1e78704834713948d8418f81aa1c4c73b411d894e27d2081c61712da3bb2072c6bb0d9a18ca05cc03118aa025c375810280a7014c70984991c01014e2548292808f025c793856d202615840238f49039a014c05c825301ca0eac070c53921a2422c0238f490346404c2b081cd00a63c9c05c9063012e15b412980e5075600c486084130856021c11b8283034208ec07084710d3e137400e877b17d629f45fc8bf5129a16044c585cc81cb065c0d0818f1442021c04b803101ca038406e86a514ea175a072cd6d023a006c7318e8b000e32642e940b9808e404c2b08f490346422c05c8495202615840238f490172073402981970346021c79390d1012e00c4860823701ca27f405b832114ed03960238f49010e404c2b081cd00a6065c0c7856d1e4e025c54182588173065c0c78087012e00c435283ab0cb5011e6088197012e063c79381a1008e039405c830308d6050c71a8c25007a00c450386b32026158c352895321ca03046598f230262406486881a30d3e08ec84580e91cfe102428284e1091a2fac6148e010527125c6fe40e584a630ca05cc46b1e4e30440d0804701ca065c5748f1f07021ad404b80310a962da487784ed01720e9c5bb40e585260924619404788d6434460881a31e4e422c01880470492054486080e501c2137414d8295057615144c640e588d6011c0a88538808f011c2358c11032e063c8098f27012e29dc7b780e518c638fa072d08b21a2404c2b18c11034606840238f2714ee039434f80312182137400e88791bda12a45fc40e5812e063c0cb8f6f034200c45a18325212612c4175808301c9011e608809f21a23c9c2b6846b012e0f5c0188c11031e065c02382530342068c258862f0d3e34ac00e8d1d120d11ae23590131e4e1eb412981468f5b304404f8197031e) (ReplayFast.packedGroup 6 0x8342b090c114ca10020e9c0890a4a422c5ba419d993e0b6425e8d7c823b06541a5852503fa3ffc4ef8227033a2c0c2fa82cb12b213b408e419d832a3b242ad4195811214940fe869f131e21c42de866881db1b647f6409f845a1694197408981121b640fe82550dd244a43164089a11607f4124825504a60ae40e98f1b1ffe1ba42928691091228641a580ed085610d4626808900662fec14a809f0abe15842b182a3032a0c3c17a87d705a6299400b8401075e3b2c1c8419584aa094c11d82fd097a1a4c89b8bab14a62efc30b812580461fb2076c6e90d220d2c2928a19211607f412481d31e3603b42198c4d052a0dda076c6e90d220d2c2928a19091207f412a908b0492094c15c81d31e363ffc0198b4108122fec77182951f9e157c2b182a3013e06540ce8fdb061e0bd407682d31d9614d204fc09f18a604920cec19d04a608ec2328545007a005c24582d30d7a2eac5df813118510ae6374908b03fa074c78d82490a4a0ae415d91328573286414a8299015e0ae2188c487097212120e9c1fd0742124c24b81d3062228520e9c77d03a60e8434881990b62053424b81910a4a0704219808d1c7e001c81383e283a70e842498f1b03a5125e1d081511e36125c24981d3806e074a24bc3a10a4a05440e0877d0866090c36b854b0b21124e63586068623186c2d985a90cba0694188440782020d8a1d0c77d02a507f66928f1b03fa087c31c839f9fa204344c941fd83fa422c1078211226600442b1851c83fb149424e41c183421622015c85900561cf42548cf683730a6c80387151861025e0a08149012d05ae0ff90ae808708040fe843c800706e4001816b0086105c1e48a1b0942285a0dcc003083605aa001c043000606e44ff8af10956011c51a41b98006010c25481b9008e286a001c16b0086000c20f84051446282c2e291911d621ee40218003144619bc2f2416b808628440b581c1165e0e7c57184ad0c1e28fa1cfc043142210940b541c189321094571416b966a000c59f8043142212a42508ae316660f3c59d840f16323a7430c8a988087010c0b58b3509522b8c2508b3307a2272c0628a9882d7010c0018b3f073e2ccc298816b095a2b8c20583b716320f3c5828a03167646b43ba416b8086000c59f816b165e14c451f81c1159e0a044e18b1913120b5c557439f873e128c571439f82d62cbc298840b163217145018eb10f72085456781c1094e28fa0e0c0e3153505ae24c8ae302d62c6424b840b166905ae24c8ae30a62280c3ba876b09262ccc1e78b3b076e0e7c582404382d6010c1e483d7080d010e0b5800300862bf41da83cb16262d9c1cf87690f6221cc862404382d614c429781c109ae14ac1e583cd161e276c02183a10eda1ddc5018403164d14ae57b91751571135e1da83bf15ed07060b581c1076a0f04203c9bb018a2a2a0e0c16b0382101c56b84a1082e2c32203c1c10a5e14ac1cf857f0ede1da43c987b109ae168425384a1026208ec20383cd146a2bc42c68f58880f08ec2cc899683832bb41e689d3018a2a720b5c16b080e46ac01383970ec21da41cf8b01080a12a4586416b880e009c0e083d507ae2c3c4ed83970e6a05aa0e0d1ab0381101e8d583bd0383128c33284051641000e331868b0d0607042ee85310a56101c239841d08e21194476801d000646ac2548b22838328448d58b1908220702345c6630d160f241e783b714222cec582839f0eda1ddc206918f16311a2e20c8b330846128459a46838cc614c42978ae313fe1a0c1ec83bf13762b5c02183a10eda1ddc203918f15b91a0e3418ae308e214c429581530cda11944bc468395c61b7c55c466f803a27c2332c4a31345198e2108429084e2b8c0e0c4a9166906e625484ad1495000e00186af0a6206e40e086a90a563b9c4bb465b83162b0a0b5c5310a5e05aa1f5cfbb07d501ae006801500d519066b888fb145101be0f9914c80d301bc03483628b6f16dc549463f8846054a05ec0bd1fd518f62cc818a8c670d0419f809c8c0b0cec49945d7a2320d6c395449d893a175c24b8caa823b33d408e431982ce0c622f7c1e70139047608e89f5092e33ca2ebc4ab09391106083800081cb039422045d381ca2da22e6c0e50cb50b2e07282ca8b83039434145b581ca198a2d8c0e50c8112ee07284ba8623039418845ad81ca257a27ec0e509f91676072863c85630394158459781ca2dca2c6c0e515a1032e07280ca8adf0394553419581ca06522adc0e5104508b6072822c845f039411740c181ca03022abc0e50f91001e07280068a8b03944e3453981ca27ba299c0e5146d051607281448a5b039471a450f81ca339a282c0e51d4d04fe072813e8987039454344b381ca27f224ac0e50d9d078607281e0891b0b0423090fe88db0cec000446b801e1faa1b3c3011aae29344c243658b7a3c4a1b1c0e503f212ca1b0c2c314d90c2e16d8da085cf128c6cc42dd9b3a34246c78c3f1b3e352c1038581070a009c1cb85c71e7d0a3e270833c8487119421a423f85ba06ca11ecabf1065062e0c5823b1dd1062e147818b047e090c11e890d095a323401b84a30932350403b8d3c847f0a3c11f890d05ce12b45c842e7806e128c24c8bff00ee2ff211fc28f031608fc48684ad170200dc2518499174201dc5cf428f831608ec1478243047a00ec699428f8316)) (q (ReplayFast.packedGroup 6 0x54c21181a320b2046471580bd081a15dc11b825f0bd61b94806812f07a20edc26c844d038a180c3bc812704ce1d0c24382af14d5049e1ab855d0666369c6d78da31a9a36940938bae8233054c2118e2b0aee04640c78237025d02f60a98423031a416405e418d803a054c21184ff02a6109c0c687d4817b04540a98423034602f4715818f86ae21c20b7c4050f65040e0fa818e806b040c01a8cc702de105c660416f820605bc6688035083a331a0b7c103006a331c0b7841f181905be64f8203199e040c01a8cc7003a101466285c502dd080e10182851709080e01a83d9198d05be01386190bc5040e64f8103181a080c01a8cc7079a05ba101c103181a080c816816e8487093408a4203998233446668103181a009c01a8cc7072e1d9476d820307aa127c6654203803a333c30c85e682df03145c24103820633041218c9f19a204540b78203170905be01a8cc7147a092c0b74243806a10846634103806a106c66340358486330412d8c0d006a103c662403584863304081857304b6303401a845907d20a4466683d3079e057466583b90a7a330c21c82b905761cdc3c58980857716f42c942b988b202d4548844f1882006c516848107f220c2148c2431982096c2128c0c8207327c1218cc108b2040a142c0c5193d090e1488b85050a334464f8395022a28f41258243199d0a460668c9e850b096c8688c0c84b7032464f42439982185c2cc8c830b02090c606818b166d090e64185811982185c2cc8c9f0316196c59687b505060a1476d8c93061a3852120c55f0ace19520b7cccf0782330c2bf83cd198233440b78c0d193e007430c865b0f6a3b6c5608409198905be667857f162a1d8c378865b193d040e0b78b85198e333c1dd8cc3020633442138240820700740818cc5081e09060648c0c8407327c13d902f199d05be0668cc6824f1e9c21c8d310ed9045600e821f0522090408a888b1e3e0b2410f82910482007415c801d043e0a4412081150486222a08ac16f043e0a4412086e3024e185414d801d022a21fc77e8a6d0fca2c5c25f81c903f60b0c198831d052e118404e888104b60c5a08ac01d043e0a4412086e305360454443864b092a080c33d88908407087c1488a0d003a090440082031112049c368816f1122002404e80d701ea14347ca4115803a049c10f8291048205bc5068801022a1914165874713320b7c44082c30aca2242101c01d043e0a441208a0d100205bc77481270406221c08b82bb0b260bec43f864505961d1c4cc82df11020b0c164839285971e948ab42bb824e1b440b7801d043e0a441208a0d10021b8c15d864d0cbe21fc024809d08c2184a15dc01d043e0a44120829b0baa2242101c29b043e0a4432586e3092a1a0433e84df0b4e199a0b7c01d043e0a441208a0d100205bc26a888a82df087c1488241003a283477484cd0b260bec43f82bb1102200437182031e3e15541988509059622240b78ed50e9a1ca483c8edd01390b2e28b8f8506a90aee10f82910482007415d888b1e3e0b261a488908577087c1488241003a2834371829b0a7635cc325849514762242044c64301110a468348127803a0a4410f888d0dce0a6c15d8473024d0aee148801d111d0ae6004889085230a4410f86e7073d0a4610f801d04822412121cf1f1e2a0d5210fc21f08e6043410f8fd10c5d089e11d810d0476089a120c23b045b043411d818b0af625ba113c96f031508362568dbe83fb41fc007821283df203c5b0880c83b3045c7ab415f83fe0c1c0af82c883a7274477641c3867a26cc0d94021848200820e0c56f1efd06c647f90ff11c906be07d81d8835b309c0668b7a809f08940b940318286052c29681ef0062013c71f40bd8dca11d405e41ab8402141a0cec0f5068200020ccd107195905d61fb8b7c802f3a548ab4015801a005400b85cd21dd04fe0a081728007000c4b541298006412208ec003038502be00186f6813f000c397408980061ac2034c36511e50026292800900d202240fe8f1b015e047434f848914320d2c04f84bd05462d7a08ec069001204a40578089033a01a478d85f3054502be0048069011207f478d80af0af2422c08e82a305360de42f485ad1512300a094cf3d069642140d8411d801244ca057c00900d207f478d869f09122864845809f06ed0026034808903fa3c6c0578b030d3e12240e0834b2116404c106817f0ac6439409f81290012047209fd0130abe15d40cc81910546143c16e411d89620bc2057c1fd0db216ec8948f7a80d305d408e8525011207f409f8a1900d202bc14a406983fa022408e852502ea04fc34f8c4d035601a40fc85370b7106ae0d08195a11610ca0bac11d03f214940ba8f3d069609840ca81ad160e38fa09fc1af03a606bc08e81f90a4a02240fe86c50d6e1afc5d181ab0342064407f810118ea35b41128291027e03041938c131c9906ae292811d011207f4868806983f206ac53481d100d23d8a0e9c11d011207f44ef80af852e08940eb80af00ea30920d7c11d03f214942e889c1035e023c58181aa823b149404481fd023a1adc50c860b174606540e990410f5e2c0c2dc41d38112047429286b7032a286414d8b030339047629281fd023a074c72e8d5c83a717cc08e41958cf6277208ec11d032a0d2c0e981a10a4a07f484584330486313414b80af2026) (ReplayFast.packedGroup 6 0xfd44c0405180ea07e448e807504fe050c165824104d205cc1778fd9076619440288d4484d303fc080805704d23e1a165c27f02860b2402790d6859301d42b6825884ff01d42b68e8104b203fc0808f8704fe435a134ccb3080d05ce07f81011966350c1b1411f823e05ca102d0d1040a3e620cfcf15064505160a2819e84030cec10041d989a207620dcc6e7037108c623082308047008c209413d8da604f20c2c1d70309090617e8240843f087c616418984f206220efc4d10c5106f636b81bc83b705242d84185838e12ea016c02d205504ce273815c823b047445c81331e2a22fa099c115023a22e41658459023a22e40998185107e22fc36d81df100a03dc18a8146830b047445c9149100a0cc4451831501f6194c01a88b121ba1e22099c459023a22e40998fff117d04ce451811d117220fc45f83410db6077c08382c90001047645f888f023a20fc28881331176047449e883e8267047441f888f0136045423488ab20521c343918133116a0d144f94133823a20fc447809b022a11a445590290e1e1d6438687230be61b640f586790a321a741988fc311460bac44f8167030a021c164411d801222fa05fc72911721174455845906b207d40b48187017e0474099880504d2076a165c47102f90b2646488048587139402142bb89b2010a15cc35100120d3a157c48f1b9e37542488dbc852316f41f34237846e0a8a142c009020d07860a0814903c109ee36b8ec9092909c6216842f00f2149a12fd1330c761f1a12dc1170e39063e1c4818e8117045411b808b060a03b211bc08b040508d6004820283df1164836871e83ab007475f881281db0074484408b822a0a6c0458237052a0a6483180ed03aa16f41c741d5803a002404e825b0a2203f47a486e921162dac0ea825f20a60f5c5c741d5803a002404e825b0a221c7c07e81d70bde045428c825f099a0ef429f87a10e321e44138879705fe116c0ea81ef046909c6138811484bf0acc00e8009013a03f408a825f04e30c841c7425f80120074083863719f6338c5c6827b19f103b62dd87cd0d8203b212dc01d1aa509567b683e281170454124811505361ba41818305052a0a640459175012209ac2b086dd05360074004850121163d2449d82a12232441c083825507ae2cf4482425585362e2410b80110a65094e88c812684a3002409742378492045211ac8cf0582234a101c01d1a2908060b3907483fb3c7c47241cb839245fa0e0c11502f9068e36284c108ad00be017803702b905f60d18ca902fa129c6e341a38efa05f44e7418f803e072a0becd95031e05f412a81a280ef00dc03b418f831e3ce40c783cf1b6e12b4654418f82fa372c01d818e8347372c845818e82fb05f4774418f8b320f9c6db818f195200dc24c8dc500ee36520c7c4ad1b6d05f61298d9482f31dec3ea40798be601e434a868f0bda17d4211841d046a21c40bc8d1f07cd05e634a868f00f217b42fa82350be621c46968525083a108c21484110a3e13840be818f02f204541518075133609620bccd8d02f236520c7c453089e0a8c1e28d5e82fb1a5434780790bda17d411a85f310e234b4292841d084610a4208851f0536363c6c98d8d1b2a30fc58a87611d6205e421b8453016a28b486f8d4b03fa356480580751cf609620bcc3350e3e0d0c19440798be601e41ed841d0852088203cc68f0d12130c51885bf0ae21a5428485dd024e010c0bc85f90b961494438829b034634b4211817d00f2388c195885f15bd05f62cc817d0c4625820c6c1f503ce219a0bec1f30c4105e63478689098628c42df841d0d2a21c403a858708460f7c27e8078828f041c01a412f820e441c01a4127824e2f4c0a38af8824f04bc09390d11c31049e02d859302f237fc01183970eca3b6c6cc801d025e049c70b823b049a346c0668e0b077e10247038e091f521e6a0bccd99025e106c0668e0a82b70a0c4da412f80b630da093c1271c3204bc6cc815b076a09ec6ff415b8b32016c1f180c51d9d04be70580cd1b31049e0938e0b025e031c62c412f8b32016c4d2812780b6108461b4119905620ba05ec3e508060f8a039c0fb0881015658f8314808711c489d804300aa154436d80bc80ab18fc021c11900aa1564097829b04be071c301860108ee11bc37285f10846305c4948ee9191201cc021912480ab33b42bc847122760464336838300aa05e41f340558bee173c87c88a708e2046402a8127084610a428983dd02fa080403a80711c9a056c7ad846682fb44ec08c866d0706063a093c471227604643368383024d0156238913b023219b41c1805502f3108c093d181031d01561c1811908e244ec336817900aa049c760417988e22bd202ac6b5023219b489d838321f2355412888a70a26153402a848506ae1d2202ad13b08e204641ee91430cda0e0c1d3817900aa063a0bcc5132276229c08c866d0706131c7ad815b031d046608c842302a61c54676913b20ba05f446b8179031e01d4603417d8232108c0a985bd06e905e667685710e2a2e5c87c905d0bee173c2388eb30232108c0a98429114e44ec46b81271d821ad40c681cf034621c41a9817d02f22d1c03684c704e23bfc0e041a380ea3ca20c6d14303c20d5c43880751809049e1008aa510e10466676913b20ba11c471581a30e2a063a05ec1530846416471581a3031e)))) (q (q (q (ReplayFast.packedGroup 6 0x228401a83151f262acc45b4073917a01cc004883d029a22dc288813f1aca200c07b81ed06620d2444e811505aa059c0668c7b13ce033c60c86a3059a1c84061889b05f619340944073917a002441e813f100601cc1a2888c827f04fc0a0883c827f047445e813f02be22bc5a288b7099e2d240b9413f82be22bc5a288b7099e144444e80fd027e2834450415f917a09940f388b70a22057c45e41738a222284262888c82bf22dc091811d071a057c51d86d70c963464454881d114212541ce80ab0daa17e4539414d9e2a22f20a0c009117904fe7bc8f051f01046e0df8ffa81af0b041548910816b00dc4eb80071e0d0236289904a80e3186400e80128097012c00689e280d301a447a80711026023447f84d3022e241405a86e3029a0274483811b11b20d2409f85090a3223e40b4846310c21e843ce87910f2a035a09fc67b0d35046e0a6809d00d223d40388813011a23fc26981f1022e03d47ee8905029a027419d811b0d4602d43a5820106320d84469411b829a02740388813011a1c6c47f40cd83e215047828604816b053404688ff013a1444472806911ea01c440984d3002604fc7b4408d920e2acc4824071920e01c447f8913019901c648380cd0a761c7c22c8009013a046c47c851907ea2bcc82b80b502f601c41cd82a1085a054c046411b8a2201a447a84cf02d224141b388d302362d84231878d0f3a2182066c173120e2aac0f3806911ea23fc28884cf0a7e1e7c39180cd1e4a23645a48904819b01a447a88ff099e060c009813f036101a60348813019a23fc0a084e3120905060348813229223944828f5f013a004c2799116819b053404e8511028201a44098a0d120901a60a68907013a01a447f8f9311ca04c40978905060a0bec113888c80d31b6c04e81e50262004c034812f019a01cc78a88e5061e0d3c1b584f309b6192c33d875b11f20ffc24a875103022e6c22c84430bf20fa47db88ee819b0cc431981fc80d301a43198f1511c901a678a813100e6195c36d809d03ca004c472834f06d619ec279875b092a23e43a885f903022e6c1f48a2b11de02ac21f839d1de5004e482806911fe045400982ff1869004e03488ff022a03344838fff00263c7c47289050612204c3198072802701a447f81150026239471b890480270cc403488ff120e3ffc04e86db05360da40f4834f0cf6125400985090a2a23e407e81870e421c8c3ca875506de1a8c48282c50c9623d2009c06911fe241c1b480cd120a0a6c36d84950aae1924323915916a615e40e480130545033603488ff120e147c03488ff019a204c7b28906819b01a447f8131019a027407b8035006e10f408280dd01be05dc27284d911ea24fc483897307fa1c220bbc131024e2b2c5228904819b01a447f9149022a24142de882d09ca2b2c09340698a7604540bb8905032205e43718b39213e283457480690662078c409809d0b7a3c4c47a811703260314066906f2179064e07b8d3b0272032438b8723217905e60bc88e483230c140a0c14111c905e60a081778a2205ce0a6809c82e30c8408a4141828205c426788f482e324140a0853b0c96135440990150e3e05c43e541418282241a0b8c53b06d20a8c0f787830c660536004890682832d2c0048632827f18cc47240cb82e202c622786c50d6e032c227813f2116054c00484510d2a31040e88fb3016226fc138413f827e15dc363413f82a604fc152858510e2119468f83e0827f158c45380790751032e2bc80ca81ff3ca460381aa817b02f428c8890817f1f0c81f8286817b222c28480bd111a1b4478c84610f461ea43d5875d01fe02fc6b8888281ff04542ee8411083a41dc312887d08a6221205fc5091116027444481690a4e02f444684611e3202fc198879d0f2a1e843c880ff0239047e232817c8203118469d81bf137103fe1bf880101ae221c51d900881af0b1435581d8817f1b4407e8d6a817b149c444809d111607ac08a85090be602f444186d501ae0dc47de8f690eb6116426685b7017d035e4418341013902f629385f3017a2de4176811c817b027429380fd0be622240b4888b03d61424043880109aa14fc3cf872313da047419880d70cf6402204bcc09095a310a04ac20d196102360e281cf05a23d8a028c14902820b42027c18b023900c616d8c9c802b0b5c24140079a4a0054018863f21160054184800901fe04040a080310326432c003814d02a215b40fc83e30b2e0142018c007002a0c240fc8009009e00c402385c100a309d44844031802a1b0400a83a1006215b431740318062001c00a83030282053407f8101229207e4004804f054605f40748cb303c2025c55f817704da09d40bc404f802a050407f810103f235b409f804f047900c61d08014800f00540ed8191029a05442b681f90062023471f8007017900c60d281a11606065200ac0ff020207e401880151ada229477d81a503420d1c35b8297189a422c8158432802b0144018856d01fe04040fc80472026422c2af8561023e06441a380150b9a099c03a8c071e020e4404a411fa15200c2028c031114a014407f8031068e404c2b1892a80a307e40c8814f0ada404c2af8050806300c42b682a680a3143c12c403196060b240288075001245240fc8967133a24744c884cf024e050c018811f126a0aa44d487e70a1212bc22c845d0862) (ReplayFast.packedGroup 6 0x44c05882c301d102c602180b109ce00aa058c04d022602c406586e9020e21c40c3838306ad02c6089804d114e032c84580430dd203a426c852116ea3d34029404d819611640158fd3038e07142fa86e900f21b6c1498fff2116044c8688fd120562be4006800f002201343c28cc90f6e0d3c37e81b3056a02c2072c5490859032e05c804302261ba401584e502fa0e0c1c740b988e200aa058c6e90a72388411582f28087010c015402d88c22d548ab402b8162422c015817d083a1d7a015c02b005a044c22c80b9078603940659090817302e47508459016200b484580b903d2039c1d38113114e1f1c7a280110425039e22c80b1211602e40f4802b022620740c58ea119d61f1a05cc57908b200ac01680b102261ba42fb90f90172173c12c83c5074502e622c908b0172039c12583e081cf00ac058908b19d612d205cc113005a2e5c87c802b0162422c8a186e901960e9c1208fa5078a07240eb8239017213b4306833d20261f1a05cc6e91606452a016c0b100561ba4075908b00f200b404d80b9189212a462140b9801202e4899402d82e6002405881130bba21d40738867005a05f4232886f1ac204b2016c0090dd201e4058802d005505ce058802b02e61ba403c8009005b422c3749133017200b4798417382e6039c05880eb001200ac2668113032621a419f90fe832702c40be8465005600240b980e703ea13342ee81a903ee2192073c6e900f202c484580e682e71ba40e880b101d61ba403c8511013631220a9c6dd1ded039e36e8ef701cd03ae004809d01621ba407580790a22366a075c02b01d613ac48040eb8dd20942073c009036d02c6374801d016209440768113022a15e407382290392427c10140e7822616aa058c02b09d6044c1c7801d022a00ac275804f9fd21b74484402b80560454374804f1606161a027c02b022a1ba449b801d22321ba4093402b8056107420c8a8e805700ac0be908b151e044c374807901d100ae8458a8f0056422c08986e900f2104445380b11e9a4492015c0e70056422c08986e901d601e420880cb224a054c1f3817300ea163c0274173822621c40d2835682a7044c374857114aa064c1e391410d96301c29381a510e103ae84582ae81cf422c07582af02261ba403c8411114e039c22782570cd903ae01581130dd205cc03c8411114e114c07388771d663d342428f450392075c28d815301d60d4c199819882e7044c374866d02e6032c12bc3c70f7d090608985f7172e0c7a103ccef040e32c211ec0370561027e1af80a9013d08d609184e11fb61a9a103c97f02f9035e15580d701fa11b20ccd08b000236ac2528da08027004c0f78bdb033210645f341ef978e128c5f084ad000201dc5ef4199833203140098baf08e601c20ccc01307aa15b4009800117c20f2c2528bda802707bc0cc8baf003a04542dd801283df03145e386e917ce07bc0388bae834f109448c419997ba2ebc30e8be70dd22f1a0c2c3851e7e2c520a2c4a31b55021e88c819881070a7c10e40338066011c8458bfb0ac607440438ee3226644943e381a7030a028c04181450a59021e14d81d1141e2fec2b08f27040a08d414a8d550b560c1478a808683a3422c81790d1008e081401a8207003a004c68e841f03a2090411e4235840a00cc75682351e91090603884ad1c0508f62548e04840f011c0c7d08b154501263598049057105e670281791b1d0326103818e818b37dc1598be5018a3194064823d083638a211ecbc5019308f471c80c921a23192064cdaf019238b211ecdaf003a07bc2ee825d002503160628dae843b11cc0f74217934e085a106c01d1b1630f413c8d488403007417141fd83de16ec0e041f980ea04520f7c1130c5d012e124804a83d7044c10e41e996220f82089d02d0dd211cc102822082232f2c21c8bcc805300a4748400b8222044c005419583d20b5c294819483d31e6400041e5820e064401a41e3801221aa0f0cb150f822dc20eecb3d1959076e41a909d133901561a4805483a3386c6cd86191c390416082843d099613b20e7d08b03a2073c72186e91bf507460e8824302f907460be811503a205f408a81cf1c86076637488dc83a3095c5f4857517f605f40628c68839f17740be8e410c5e01c20e5c9d90f023c620dccd1d159906d62a881cb0aa506c605482ad137106ae6218c6d0c3231ba06bc0d7121e0ab406b894282e71b5c0b9404f8cda013a0d0c115060a021a0cac1dd05ae0b6c65a41038bfa02a4230810283271824308419181f61fea0c3c335023203d401a417b836a05f20bcc01d0c3a004a0bbc107029612ca0b9c3f90cd6160c13d848882bf1a8c356862681630e9c05841538ba202820a6c6770cea1e1c7f941418dae186c58e40cf80ea033a09fc45f1d0d04a60838b82810f022c2b4402b8dd20dd4816908b0f7e04a409f83e70e2a098c0a08871010e10b44d8802a810f422c043413fa116107409f41418af209ca09fc579202600aa094d08b001201e436e8fe9020e00aa073c5850b3d021e0a9841d02c204a42088079010e069461940878a4e041c854808703fe0d5445387bb01c6039c1fd8f028253107409481b9224904a60a9841d02c204a48928937022904a620e9125003a04542c3911921062812067c0071e2d030e08a8baa80e722f409f8009020e200c41e80f700e6)) (q (ReplayFast.packedGroup 6 0x82c00585a30f623ac40268d0d129a02ec141801b1cce280c6da404d803a3ae46c7400b803a1334021807904f200042ef80611a1a3ae43df883500160132030c581082a41143d883890fd23a6c05689bc80ab007419b403f81e21334845801d2249003e0218078801b1b6c0cf4001803a0004078800f21160032007c0010012059400e800f007e05f423081911e2a1b6c28f8322807f107c019869e801f422c000801d01e20b6c55e800101e200740078b5f003203ba007c00101e2007416c8009007e06bc040820f0422062c007856108761a1c106828d0bb20154135403f8476000400e80f10102092401f8019028100fe00e80f1004a0b645298d071d223602000c009020e00d4004801d0dd20a1403c8001003a00cc7a48276800300743748079002a30246108001056645d484580191706294c6518c9d0f82082c3b187650de23b6c1d2801d194601e42ef8207030a15fc652802d877a4492001c4610da2150c3d187ab0e1e1e743a087a902d214340fa835f0bfa02a404f82891e3a08c40d88ef920ee3d0401f858100f6026400180668017044c004899d09aa002400589410226267425b80a68017044c004899d014e118408881ed001601844b39043023a0194573899100de133408d802c80df029c89a819480c3267405384d503ed002e0898009133a029c2308111005601e40c1893501520384005896716123f1403780610311038649a80a9014e1184088811d00ca2b9c01680e113221334762863c801707ec0898009133a029c23087f10fe604c417b837b068e002c26682e903b506564c0814d151905be8ba818a8227422c747816f0012148489d847109b205f40898a2b22662c9426e418d991e02ba0c3c0fb09a2096a0b7c009003a05bc1c18d23022905be004816e824b01a423088c680631ba486882208047008c018908b176100c60928023006208ec0c5804b007634945df40318dd201e40be861700e609240c3908b008e34345fd8ca317e625342b087b1050607346a780311751061e0be908b018e310a092c023211636fa011c17d030e008c0c68395008e0252011c17d0dd201e430b80730492008c0238125172a176c5c1402382fa185c0ca8023018e308a0cacb95143e2dba0c6cbbd018e312a0c3c17d0316012c11d8eb91e4e030c06383ac82f301cc230883a8107020c0bc417f810615a2039c08300e505d6041823680d3020c0344171810606320b7c0830405059604187fc8227020c65d4111810632f2082c0830e3d039604182a281b7020c1c740d58106420a05fc08312c502be0418964814f020c4cf40938c2e01e200ad08b05b60cc46949175196200540258c810b02062c01290811945022e0418115011608dc5748568812318cc04e88e70676236c0488908809b275448440118106068411b400d81021ba401590d10af2010c0268d2916be0e0c00c902b1fa20ae47d28af9001a00440ec822b045e173c29c854f01c902060409175021a09340e187c6810345d45af40318b023a6c1c589eb047e36e200ac483002a00c203fc28116dd005e854801680f3367c8458dc100f201fc6ec80770932374a03fd08b0946370203cd08b0d3101c65928f5b0c9e0d6a02ec28f0f8d01666eb8dbb1772008c688403d843e01944044027814e035200dc5ff1fe216bc143401796720df435a81048027004c8458bc88027006c5e7801317b2005c03c802b070a061c2088ba5179a08242e480810852144c5b8802702e22c54581811302ea1d8401a84851d622f441f780db086e0444376803d0765006e0098bd9083a005a009c013002f12a45ea40139a6a01fc07180711536004c0f087651db6006c5d68017148d006e03f8037072a17740f087651db601745b882150b8a2f340498d370952038c5ea801b169e01640b7407f872a01fc01a4019863600640bf89a70422410c15c407180e240bc0574071846608145eb8071175902be6338bd7175a062c12c867080ff12b45e4405d97922dc45d2805d15761cfc3b381e080bb2e945b882791792171c0138c870bc5005e30c824317ad002e2fe80a906be07d463c802d115a2e2c38380170f3a1ea402e80610e823c743e185c700f6000c03f80bf0e05000e00180af13d6002c39c40bf8152059c0b280be80cf171c00f80670e661bea0c9d08b052104660b9811922b105361ce8968828308042568c2082071b5c34b8e570379035e00481410dd240240c9830505fe181c30d8a15122a19ec2da8b310612414c15e8249029a306c081906301ae00542418e7510bd05360c981410dd20bfc2da86070c3628548048a3b20a629841e481948283064c36b8141029a444c01541938326002408a817309d6137c80481070076097a0c9c0432012046672b8ac88207046419a819d06510386156810280a30144070417b83fa05ea067c4eb019d01460038050831b039c0ea40ed8ac203b203cc6e900f1044e08988a6830f044c7d741758226450a0b9c2c3005505c615d802a82a7001c1f5412d816a0c4a076c56b02e903ae845912481cf039c3748115200a0454073830317ed039e0b880e681d3001c0ae40e781ce03b40a9838e81cf08740738a0d022a16ec2b4856d022a0a6c03a824d056d039e07381f90a45039e08a85bb05460a6c126829881970fa427a401788c2005c73c40b183e60632026c04d0196) (ReplayFast.packedGroup 6 0x3440df80a50202013409c4033817e1b4403780610002209408a801b0fc21f8c0fa895b0a163c643ce8ef90efe1e5448b803f0b36017c090803312aa19cc23d84cf128a06ec1ce8041129e02dc3508a5b07d213dc435404188f6142c78c87a30e1e009c3d5879d0f2a1b44743902903961894031807d00820b1427c816d0de500ce2708033151a218c4a7405f80c202fc0378825022a07d4368801b12b6142c78c8ef9122e00fc2cd87a30f561e743bf87a10f221f8c3f0800112720d7403f89550246138402f894f0bf628a41ce84c90c4a0104044405f80de017a01fc01b12b6142c78c87a30f561e743ca87a10f2228040af894f016e01ec49c803f12aa01fe2678b60807f405401f81a308f2032a03dc01b12b6048401989550ce60b144a28a5b10d5017e1d3805e80df02fc230806d80ce0004471404d81f20132033c00d015e11c40068061057e019c274896680cf0034238882703da01944b386e109ca340c89f808d10da071c4ae806d12ae134408b81df00ce11ec355877280db0034095845b12a206340a64067822e03dc268813880c30004441405f873211940bd405d82b22d6c47140598002242202ac3f5074e03b454885e1089e11f423f8a2d010a01b4550404d81e61bca021c0d7069a0272013c05f004d01062e187bc807f0e9c55b403389c244d2009c00f002500be275802d800e03aa006c4710019007614c80e4801b147c00e8fff001900768528fff0dd20004097401b92ce078c00d8961017e1184368801d02c606047ef802581fa0b9200ec0bf003625846bb8af307d2253c28881ca8037259c7ff886b03ce02fc515894f0156117c06d88e70136034c385877f13b20fa423883b0801f00641598a3d0cda422c007838301b63ba403a9125151e02d486e8d2a801f3ba400d8019056628f4336804300b601d400080691202205488c809d0e9e144408081dd01b625d486e800e803700641598a3d0cda00040048908801f092c007401987b60f5c159800100d240b40dc400f816605fa005c00100d1001630f809280030004023800b000a006400d81510286052c34280ef202634942b090bb011e003c060401b8036000400c908b008e0014016801d00f2002c01b80250d0a09d401f8eb90046414c80985471e0e152c2b08afb131900960128000803700048458005008e002c159814f00361a12012d08b0035005e6198016803315b400040059606000600e80250002422c0198041000a00648ba8cb1148615f416c802f018901063748d63017207aa00cc01d00660062002d08b006600942cc8004803300d4342801901dd001600e8aa3000a1ba403c401985b200646be40338066007484580410616328a020cf2703a209241598bfb0aea08ec00e90d100f212b45c18cb1190209dc0208ff502b62902012c0252116007489284e100aa01348ba801d00460ef402c8a5300ba12b45df405d803a01e45c18ca3193a32941c2820b0afe1f1c18884fb194e26543e04059803a017202ac01d006a363c16c8d7d051e126a026cd1f0dd204cc015402f80323622016c01d00f2002c84584eb14620012007c28b0141002e007856d001e28f48ba801d02ba002c6cc400f803a422c0079124803f09244b7400f803a00b4017908b001e002c0988d251d7208ec2518c43176234346df801f00823d0c20a402f805a003c005801d02ba00bc02684f11a550136845800b01fe00ac2518be2805f00b4007800b02ba422c0748f290b260964809855f0ac200bc3778ed7016a11ac167402f805a003c005815d2026158c2af908b005e301c794859304b208941118e89009a141479b404d8b26096400e908b001603a4794815d03fe0ae437e83e304c20ce40718b4c805b003c005802580ea3ba2007c00f0566049a007c127003a311c007804300f209e46a8908b1b76006458a8d870ece082c00e908b1b760e146eb82d9195a3ae4688802d00b1003e00e8025001d00fe2ee801d17c600fc2548c48807f00742ee8be3050212a46d6402d8b02177c3984025803a2ac200dc01d003500162ee8005007e00142ee801d095200b402a802500c210bc1eb801b009901860128005095200b402a840521ba177413a804d016a0f141c340258bba0014254802d003a016c01284050046006c342402d803a312400d82811b59009600285dd085e10cc016802521ba007405a83ab187900b600e857d00360312012c20b00aa151c00e84990f821d8475883bd005a0094622405580160074623828121ba36aa016c5dd003a006c03b8684804b000400e8281004a43746d240258b8a0fc40c284ef0afe149c0d28da2800b00742ee9125012a44cc3e38141012e00141408abd1f1600942568b83193a082c02a842f194e00b42e28ca50afe061202ac405035900962ee801d0f8e050404b8281157a3e2c8928005226602546518bb11b02082c06c8025080a05f40118082804b025c01285dd085e36d401683890b8a01f433f8db2809b007403f81ee807f00745f1801b806e437486084dc800b0f141eb80050f65002e00e800b1dd228f47b0908b056608ec61f8d8f1b3a3a7c684400b801615d4845801d007e404c19b400b807e133400e908b001634941c08210801700742668fa3007e0074266804300f208ec02a803707ce119422c83e3073a128c6218be3040236fc13c82171b02))) (q (q (ReplayFast.packedGroup 6 0x8c22c8017099a000432c4017899a00d400082ff09be139440480fb002d00c60038030806b00d484582e71b1d00d6003818e8067363c37a8d0880070be418181ff00d604c47ed816b000500865d88d0d1b7e00846514025976209f46864003888e162c012818b0506000a012c2990049007614d801c805f03ec01a402d805a00bc0068033001200e418a803703c900e600d80730da600340f68115007244143ad87a51f2605e465c40398dae003401582a1003620ec27988b2806f00bc019801b002601cc01b813503ed00de0048146806700340198001111500ce00080330012003401580bd05d62202019c009000201cc368802f0e360272017c0011001000e001800101ca002c017800d00120274019801b111611844c14033864200bc001803300720394000800d099a1cac01b817d00ea00ac01f85d70912462412a403f81ca0ed4892403981ca000400684cd0e5600242358039047a404c05a81c5029215841678d2a8073003408f803780ea11640828055043608d41d380708067000c0058001005e0034072890108c21962017c001005a00bc0678908805f000c1ab83f3000200b403a8025001617f407288e90da60db43a987410f860864017863108e2069c715402f8006002c00088e9120613fc57f402d80022242001c00300022004506811c800700bc5ae802f005a0094000800b055a1b7401588110fb21f6c40a80430542000c407402f805e000440b402f941a0162016c001001a417c40b4025805e00e40168025069200da016c02d005e00e2016c02d006634bc01f402f807e012401780d7008e208426a8040809300bc06b8047005a00cc00580cf12462bfc288885c808f011c01780d7005a00cc0248075032611c44974049809200bc06b882080930004463800b0582061c01780d7124a00b401985bd13c1011e00582c1099a139427584df0082206c0c3891e808307dc005402f808200bc01b4041866200b401985bd02e6002c57f848d0a12144426684d5064a2084067885c804b01040238001006e201c006802d006627dc6a3809d0662231c034812502ce0092023c037008e00be006802e808f002c01f86d10a7600ac020802d00660c142de8037020619b428484cd0002033402140418002230a01fc001119500e600088c4805b08ec016402f8002231a016c001119600040168033022a28347748227100e0bec7c7402d807e002c01c801b0066045401681f3008200bc40d8895027a1d5c3ad87190e22061c07d8137027e247c087838d1235010601c802d022a215c0208ee91036225407b8128808300b401c801b03e600fc00586d30066045427583730eae1d1422a8301121605bc10c8c0b05c2346448f402d807e002c00d8033022a11840fb898316a2133426a850902322084016885c807f002c020803f08c205ec2329067022a00cc00d846103ee260c64d84cd10b6016c0a94041807224b201fc0331dd2045401f881e805b0454016403f862a3e3a01cc00d006f00044664035824e001c01a4033800221f2018c08122ea0f3c1e985930066161c01c80e70b7a00c41dc83cb0ae600040be8105152203b41f6872b024d00ce01983cf07a6164c2de803107720f2c01b8001020a2a441cd80a32232292201bc3cb072a073a019c001079e0f4c07485930b7a094c018c3cb006205f4000806908be0f3c1dc83d3006e46c489f84e9084a071c524845b0066202c26888ea80670f3c1e583b9006500de47881b50067102c228844f039242ca018c031079e0f2c0b083b9000201a4504908f072a237c22f81ce806300041608068802f01a440488d100ba1c7436888e2800f009c0038017001e404c53b8d24802f00c40a8808b020d001e75c908b0062001c0738106800f00dc00390c10212037400b859d00a5005e01b800f1dde00cc1f0802b008e00fc21981a5002e11940d28037000e4304004826f025a0cb4224403f806e001c08480df0a9643040238445080a39f480985610802429c024850280673bbc01580b5008e003c01b8001077a0edc02b8595086a10bc0198007034a066c73f85d308960412019c3b7077a041c085897d089605da018d08b006200dc01980071d2d00ce3158031806600c46cd86611b1d00ce03b8031001e15b401183c909b900c600c80310a8e15b40118047044100c62b68001005601e400780470066008c0be80410062013401f87651db6179a026cc3f001e00ac03c8001018e2ec41db840b1766074c5da40418066003c2b680231b3900ce20b8047001e00ac03c856d000200cc6df803f14ce10146e14033882e0ef42028197005602d403c8001006636d46d98d810b8a01043dc85e48083082c2bf87328067011c007803f006602d46c18d9302a2437416b8da4807f2c543e08b6e806700ac03c800114cd00c622c80310009009e272800d00b1006e00088e90036019c0008027005600fa013c01b01ae00241988033099a01b408a8001004e01a404e81c102321b444e680f1082e4492019c06d0002009c01940258da20092019c0670066006c06b8009016201b40208001013a143429f879f0e460cc4396404180ce00cc00d802b000200fe36b82a111c100ce00088e8804f1184034401b80ce258403780bf006607c40338131053a31e43d1870f0f421c640308001022a006c3f087e3004e256c03286b90a16) (ReplayFast.packedGroup 4 0x19440a40058032005c08a810d001e008c2388017022a349401d91250032005c0008115003601a43698d251e4e00541b687570e76043400784cd0046116467887e7043e062c10c804b120209141238f830009006600b81151a4a00ec5514005802e0004034802b000a045401e4017802e00648a4800d06ae0fcc073908b1b42051400b84e70033005c00e9189002e007400c807521160f9c1f1839d00020c240104019804a000400b801d003203a404e802b01ce024406a88e7120214447de402588aa007600e9175003a005c07381550046000418484cd08b2196200ec007002e039c0c7401980ea005e00c80170b7a036a00cc01701b6005c0128019211605d400e824f182d00760ba801d0392055a012c019002e115406d4019802e006401381748033133400b802f02e1005e01a9175002e003c845801907c60e741f38001004301a44738641207900668458017001e00d412486e904760bfc00c8051050a13c40108dbf0946375a010c021159201e40008069094634340d58bb11b02009474c82d7058e1ec467080c91d362b646da87011379008600080691b76344431a86f88033422c00b80191b7e32c42528dd680330064007908b006a09242518020803300d48458249002e08ec6dd8d11005232b200bc0350032008c23880350032)) (q (ReplayFast.packedGroup 3 0x4400480e7141a04c4003801302aa0be400a846102fa0f544848f890076007c4e4818b01862efc37a8a70802b00140008009141a2402009c005000e039c0988ee90062261c5d6908b12de062c0194011800200140048a0d009d002600080091dd200b40088013002a3494061804b02dd004e0008009002200b400a801280230014116802c80130014000801b002e00640088d2300120a14043401b8002005c40a800b000a00042668019003611846918009013a455c3d08719002205f40fa82f7000e08ec07a813b077a007c65280451901006e000801712010066000801704a2242200bc001000a0c14574812e802b) (ReplayFast.packedGroup 1 0x180590002440c0024003801a00060088d25000a002400380010022003c01d91750005001e000801106e900060058001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26672 : (runProg 6 (evenMask 217) (s26672,get4 s26672 0) p26672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h58 h82 h86 h88 h90 h100 h102 h106
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4921 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z6064,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,Z6876,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z7648 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z5196 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,(R (R Z6354 u28 28) u88 88),Z1096,Z1096⟩,⟨Z2125,(R Z7054 u88 88),Z2125,Z2125⟩,(R u127 Z3164 127)⟩,⟨⟨Z496,(R (R Z5413 u60 60) u86 86),Z496,Z496⟩,⟨Z1430,Z6571,Z1430,Z1430⟩,⟨Z2343,Z7297,Z2343,Z2343⟩,Z3359⟩,⟨⟨(R u79 Z660 79),(R (R Z5837 u60 60) u62 62),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),Z6732,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),(R Z7491 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4965 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z6094,Z941,Z941⟩,⟨(R u102 Z1966 102),Z6917,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2881,Z7689,Z2881,Z2881⟩⟩,⟨⟨(R u102 Z291 102),Z5265,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1186,(R Z6394 u88 88),Z1186,Z1186⟩,⟨(R u58 (R u42 Z2148 42) 58),(R Z7084 u88 88),(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,(R Z3229 u122 122)⟩,⟨⟨(R u79 Z544 79),Z5496,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1482,Z6611,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z7343,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3451⟩,⟨⟨Z714,Z5954,Z714,Z714⟩,⟨(R Z1787 u36 36),Z6774,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2671 u36 36) u50 50) u60 60),(R Z7512 u88 88),(R (R (R Z2671 u36 36) u50 50) u60 60),(R (R (R Z2671 u36 36) u50 50) u60 60)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5073 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z6144,Z980,Z980⟩,⟨Z2004,(R Z6948 u88 88),Z2004,Z2004⟩,⟨(R Z2961 u122 122),Z7751,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u8 Z359 8),(R Z5314 u86 86),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1202 8),(R Z6474 u28 28),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2229,(R Z7108 u28 28),Z2229,Z2229⟩,(R u127 Z3255 127)⟩,⟨⟨Z594,(R (R Z5652 u60 60) u62 62),Z594,Z594⟩,⟨(R u26 Z1512 26),Z6648,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2477,Z7389,Z2477,Z2477⟩,Z3536⟩,⟨⟨(R u15 Z739 15),Z5995,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1851 100),(R Z6806 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2700,(R Z7529 u88 88),Z2700,Z2700⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5136 u60 60),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1063,Z6250,Z1063,Z1063⟩,⟨(R u8 Z2050 8),Z6985,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3114,Z7840,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z440 65),(R Z5368 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1366 u28 28),Z6542,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2277 100),Z7131,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3296 127)⟩,⟨⟨Z617,(R Z5748 u60 60),Z617,Z617⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6691,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z7432 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3632⟩,⟨⟨(R u79 Z757 79),Z6024,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1867 100),Z6834,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2774 u38 38) u50 50) u62 62),(R Z7576 u28 28),(R (R (R Z2774 u38 38) u50 50) u62 62),(R (R (R Z2774 u38 38) u50 50) u62 62)⟩,(R Z4545 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4941 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6070,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1954 102),(R Z6887 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2846 127),(R Z7662 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5203 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R Z6362 u88 88),Z1154,Z1154⟩,⟨(R Z2133 u106 106),Z7062,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3211⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z5417 u60 60) u62 62) u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1440,Z6580,Z1440,Z1440⟩,⟨Z2348,(R (R Z7308 u28 28) u88 88),Z2348,Z2348⟩,Z3380⟩,⟨⟨Z695,Z5857,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7498 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5032,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,Z6108,Z951,Z951⟩,⟨(R u102 Z1970 102),Z6927,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2885,Z7694,Z2885,Z2885⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z5289,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u8 Z1190 8),Z6406,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R u58 (R u42 Z2153 42) 58),(R Z7088 u88 88),(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z555 79),(R Z5502 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z6622,Z1495,Z1495⟩,⟨Z2401,Z7351,Z2401,Z2401⟩,Z3456⟩,⟨⟨Z718,Z5960,Z718,Z718⟩,⟨(R u100 Z1797 100),Z6791,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2682,(R Z7516 u88 88),Z2682,Z2682⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5080 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z998 82),Z6152,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,(R Z6955 u88 88),Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z7756,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u8 Z369 8),(R Z5324 u86 86),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1274,(R Z6486 u28 28),Z1274,Z1274⟩,⟨Z2240,(R Z7112 u28 28),Z2240,Z2240⟩,(R u127 Z3259 127)⟩,⟨⟨Z603,(R Z5705 u60 60),Z603,Z603⟩,⟨Z1530,Z6659,Z1530,Z1530⟩,⟨Z2492,(R Z7398 u88 88),Z2492,Z2492⟩,Z3589⟩,⟨⟨(R u79 Z744 79),Z6002,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1855 100),(R Z6819 u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2719 49),(R Z7548 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3832⟩⟩,⟨⟨⟨Z175,Z5145,Z175,Z175⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6294 u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u102 Z2059 102),Z6994,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3119 u122 122),Z7849,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5372 u62 62) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z6547,Z1376,Z1376⟩,⟨Z2287,Z7135,Z2287,Z2287⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z622 15),Z5823,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z7442,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642⟩,⟨⟨(R u15 Z761 15),Z6038,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6841,Z1871,Z1871⟩,⟨Z2781,Z7595,Z2781,Z2781⟩,(R Z4647 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4948 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z6075,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1958 102),Z6891,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),(R Z7673 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5207 u62 62) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R Z6368 u88 88),Z1174,Z1174⟩,⟨(R u42 Z2138 42),(R Z7068 u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3218⟩,⟨⟨(R u15 Z513 15),Z5451,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1444 u90 90),Z6594,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u42 Z2361 42),(R Z7315 u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3397⟩,⟨⟨Z703,(R (R Z5862 u60 60) u62 62),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z7503 u28 28) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5052 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u81 81),(R Z6124 u28 28),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1974 102),(R Z6934 u28 28),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2909 u88 88),Z7719,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5301 u60 60),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u8 Z1194 8),Z6428,(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨Z2210,(R Z7092 u88 88),Z2210,Z2210⟩,(R u63 Z3247 63)⟩,⟨⟨Z565,(R Z5506 u60 60),Z565,Z565⟩,⟨Z1500,Z6632,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7357,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465⟩,⟨⟨Z722,(R Z5976 u88 88),Z722,Z722⟩,⟨Z1809,(R Z6796 u88 88),Z1809,Z1809⟩,⟨(R u100 Z2687 100),(R Z7520 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5085 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z6160,Z1005,Z1005⟩,⟨Z2025,Z6968,Z2025,Z2025⟩,⟨(R u127 Z3057 127),Z7764,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u8 Z376 8),(R Z5346 u86 86),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6514,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2246 42),(R Z7116 u28 28),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u63 Z3272 63)⟩,⟨⟨Z607,(R Z5731 u62 62),Z607,Z607⟩,⟨(R (R Z1548 u86 86) u90 90),Z6667,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2501,(R Z7406 u88 88),Z2501,Z2501⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z6008,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1859 100),(R Z6823 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2733 113),(R Z7554 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5169,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1079,Z6312,Z1079,Z1079⟩,⟨(R u102 (R u100 Z2067 100) 102),Z7016,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R Z3123 u122 122)⟩,⟨⟨Z459,(R (R Z5395 u60 60) u86 86),Z459,Z459⟩,⟨Z1390,Z6555,Z1390,Z1390⟩,⟨Z2300,Z7156,Z2300,Z2300⟩,Z3320⟩,⟨⟨(R u79 Z645 79),Z5828,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1630,(R Z6719 u28 28),Z1630,Z1630⟩,⟨(R u113 Z2568 113),Z7451,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3649⟩,⟨⟨(R u15 Z765 15),(R Z6047 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z6846,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7637 u28 28),(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R (R Z4729 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4955,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z6084,Z917,Z917⟩,⟨(R u102 Z1962 102),Z6896,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2872,(R Z7680 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z258 8),(R Z5220 u60 60),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1180 u88 88),(R Z6375 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z7079,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,(R Z3225 u122 122)⟩,⟨⟨(R u15 Z524 15),(R Z5463 u62 62),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z6603,Z1470,Z1470⟩,⟨(R u102 Z2382 102),(R Z7333 u28 28),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3434⟩,⟨⟨Z709,(R Z5869 u60 60),Z709,Z709⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6767 u28 28),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2647,(R (R Z7507 u28 28) u88 88),Z2647,Z2647⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5061,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u81 81),Z6136,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1978,Z6943,Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7730,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z5308 u60 60),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1198 8),(R Z6455 u28 28),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2217,Z7101,Z2217,Z2217⟩,(R u127 Z3251 127)⟩,⟨⟨Z587,(R Z5606 u60 60),Z587,Z587⟩,⟨(R u26 Z1505 26),Z6642,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7381,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3505⟩,⟨⟨(R u15 Z730 15),Z5990,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1847 100),(R Z6801 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2691,(R Z7525 u88 88),Z2691,Z2691⟩,Z3810⟩⟩,⟨⟨⟨Z139,Z5099,Z139,Z139⟩,⟨(R Z1021 u88 88),(R Z6239 u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2030,(R Z6977 u28 28),Z2030,Z2030⟩,⟨Z3068,Z7833,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z5360 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6536,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u100 Z2273 100),Z7123,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u127 Z3292 127)⟩,⟨⟨Z613,Z5744,Z613,Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6676,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2505,(R Z7424 u28 28),Z2505,Z2505⟩,Z3617⟩,⟨⟨(R u79 Z752 79),Z6018,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1863 100),(R Z6827 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2744 113),(R Z7559 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4057 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z5191 u62 62),Z194,Z194⟩,⟨Z1086,Z6338,Z1086,Z1086⟩,⟨Z2083,Z7020,Z2083,Z2083⟩,(R u127 Z3153 127)⟩,⟨⟨(R u42 Z474 42),(R Z5409 u86 86),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1426,Z6560,Z1426,Z1426⟩,⟨Z2318,Z7164,Z2318,Z2318⟩,Z3326⟩,⟨⟨(R u79 Z656 79),(R Z5833 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1648,Z6726,Z1648,Z1648⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7480,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3666⟩,⟨⟨(R u79 Z785 79),Z6058,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),Z6867,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R Z7641 u28 28),Z2806,Z2806⟩,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4934,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),Z6066,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1951 102),Z6878,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2837 127),(R Z7649 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z5197 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z6356 u28 28) u88 88),Z1129,Z1129⟩,⟨Z2128,(R Z7056 u28 28),Z2128,Z2128⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z5414 u62 62) u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1437,Z6574,Z1437,Z1437⟩,⟨Z2344,Z7302,Z2344,Z2344⟩,Z3372⟩,⟨⟨Z671,Z5853,Z671,Z671⟩,⟨(R Z1657 u88 88),(R Z6734 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R Z7493 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5009,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z948,Z6095,Z948,Z948⟩,⟨(R u102 Z1967 102),(R Z6918 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2882,Z7690,Z2882,Z2882⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5266 u60 60),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1187,(R Z6395 u88 88),Z1187,Z1187⟩,⟨(R u58 (R u42 Z2150 42) 58),(R Z7085 u88 88),(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z545 79),(R Z5497 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,Z6615,Z1491,Z1491⟩,⟨Z2390,Z7345,Z2390,Z2390⟩,Z3452⟩,⟨⟨Z715,Z5955,Z715,Z715⟩,⟨(R Z1788 u36 36),Z6777,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2673 u36 36) u50 50) u60 60),(R Z7513 u88 88),(R (R (R Z2673 u36 36) u50 50) u60 60),(R (R (R Z2673 u36 36) u50 50) u60 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5075 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z6147,Z989,Z989⟩,⟨Z2006,(R Z6949 u88 88),Z2006,Z2006⟩,⟨Z3018,Z7752,Z3018,Z3018⟩⟩,⟨⟨(R u8 Z360 8),(R Z5315 u86 86),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1235,(R Z6476 u28 28),Z1235,Z1235⟩,⟨Z2236,(R Z7109 u28 28),Z2236,Z2236⟩,(R u127 Z3256 127)⟩,⟨⟨Z595,Z5660,Z595,Z595⟩,⟨Z1514,Z6654,Z1514,Z1514⟩,⟨Z2478,Z7390,Z2478,Z2478⟩,Z3542⟩,⟨⟨(R u15 Z741 15),Z5998,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1852 100),Z6815,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2705 49),(R Z7543 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u8 Z153 8),(R Z5137 u62 62),(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1064,Z6256,Z1064,Z1064⟩,⟨(R (R Z2051 u36 36) u38 38),Z6988,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3116,Z7843,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R Z5369 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6543,Z1369,Z1369⟩,⟨Z2278,Z7132,Z2278,Z2278⟩,(R u127 Z3297 127)⟩,⟨⟨Z618,(R Z5750 u60 60),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6695,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z7434,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3633⟩,⟨⟨Z758,Z6030,Z758,Z758⟩,⟨(R u100 Z1868 100),Z6835,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2776 u38 38) u50 50),Z7578,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,(R Z4547 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4944 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6071,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1955 102),Z6888,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),(R Z7668 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5204 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z6363 u88 88),Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z7063,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3212⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5439,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1441 u90 90),Z6583,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u42 Z2349 42),(R Z7309 u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3392⟩,⟨⟨Z696,(R Z5858 u60 60),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7499 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5033,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z952,Z6112,Z952,Z952⟩,⟨(R u102 Z1971 102),Z6929,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2906,Z7695,Z2906,Z2906⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z5290 u60 60),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1191,Z6410,Z1191,Z1191⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z7089 u88 88),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),Z5503,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,Z6623,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7354,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458⟩,⟨⟨Z719,Z5966,Z719,Z719⟩,⟨(R u100 Z1798 100),(R Z6793 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2683 100),(R Z7517 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5082 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z999 82),Z6155,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2016,(R Z6956 u88 88),Z2016,Z2016⟩,⟨(R u127 Z3050 127),Z7759,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u8 Z370 8),(R (R Z5325 u60 60) u86 86),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1280,(R Z6488 u28 28),Z1280,Z1280⟩,⟨Z2241,(R Z7113 u28 28),Z2241,Z2241⟩,(R u127 Z3260 127)⟩,⟨⟨Z604,Z5728,Z604,Z604⟩,⟨Z1536,Z6660,Z1536,Z1536⟩,⟨Z2493,(R (R Z7399 u28 28) u88 88),Z2493,Z2493⟩,Z3593⟩,⟨⟨(R u79 Z745 79),Z6003,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1856 100),(R Z6820 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2727 113),(R Z7549 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5146 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6296 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u100 Z2061 100),Z6995,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z450 65),(R Z5391 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z6548,Z1381,Z1381⟩,⟨(R u100 Z2288 100),Z7143,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3316⟩,⟨⟨(R u15 Z630 15),Z5824,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1627 u28 28),Z6715,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2534 113),Z7445,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3644⟩,⟨⟨(R u15 Z762 15),Z6042,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),Z6842,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),Z7630,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4949 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z6079,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1959 102),Z6892,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,(R Z7674 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z5211,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z6370 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u58 (R u42 Z2139 42) 58),(R Z7070 u28 28),(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,Z3219⟩,⟨⟨(R u15 Z517 15),(R Z5452 u60 60),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1445,Z6595,Z1445,Z1445⟩,⟨(R u102 Z2376 102),Z7328,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3399⟩,⟨⟨Z704,(R Z5864 u60 60),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7504 u28 28) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5054 u60 60),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z965 u81 81),Z6130,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1975 102),Z6935,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2910 u88 88),Z7720,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z5303,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1195,Z6430,Z1195,Z1195⟩,⟨Z2211,(R Z7093 u88 88),Z2211,Z2211⟩,(R u127 Z3248 127)⟩,⟨⟨Z569,(R Z5507 u62 62),Z569,Z569⟩,⟨(R u26 Z1501 26),Z6635,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7359,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3467⟩,⟨⟨Z723,(R Z5982 u28 28),Z723,Z723⟩,⟨Z1817,(R Z6797 u88 88),Z1817,Z1817⟩,⟨Z2688,(R Z7522 u88 88),Z2688,Z2688⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5086 u60 60) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1010 82),Z6163,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2027,(R Z6971 u28 28),Z2027,Z2027⟩,⟨(R u127 Z3061 127),Z7766,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u8 Z377 8),(R Z5349 u86 86),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6522,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2249,Z7118,Z2249,Z2249⟩,(R u63 Z3273 63)⟩,⟨⟨Z610,Z5740,Z610,Z610⟩,⟨(R Z1550 u86 86),Z6668,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2502,(R Z7408 u88 88),Z2502,Z2502⟩,Z3614⟩,⟨⟨(R u79 Z749 79),Z6011,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),(R Z6824 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),(R Z7555 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5181 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1080,Z6328,Z1080,Z1080⟩,⟨(R u102 (R u100 Z2068 100) 102),Z7017,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u42 Z463 42),(R Z5404 u86 86),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1392,Z6556,Z1392,Z1392⟩,⟨Z2315,Z7158,Z2315,Z2315⟩,Z3321⟩,⟨⟨(R u79 Z646 79),(R Z5830 u60 60),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u28 28),Z6720,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2570 113),Z7471,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3661⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z6048 u88 88),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z1897,Z6864,Z1897,Z1897⟩,⟨(R u102 Z2793 102),(R Z7638 u28 28),(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R (R Z4731 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4962,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,Z6087,Z922,Z922⟩,⟨(R u102 Z1963 102),Z6897,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2874,(R Z7682 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z261 8),Z5244,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1183,(R Z6376 u88 88),Z1183,Z1183⟩,⟨(R u42 Z2145 42),Z7080,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R Z3226 u122 122)⟩,⟨⟨(R u15 Z531 15),Z5484,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z6604,Z1478,Z1478⟩,⟨(R u102 Z2383 102),(R Z7338 u28 28),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3436⟩,⟨⟨Z710,(R Z5870 u62 62),Z710,Z710⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6768,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2654,(R (R Z7508 u28 28) u88 88),Z2654,Z2654⟩,Z3756⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5069,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z970,Z6139,Z970,Z970⟩,⟨Z2001,Z6944,Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z7733,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z5310 u60 60),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1199 8),(R Z6456 u28 28),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2219,Z7103,Z2219,Z2219⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z588 u28 28),Z5639,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u26 Z1506 26),Z6643,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2454,Z7383,Z2454,Z2454⟩,Z3510⟩,⟨⟨(R u15 Z731 15),Z5991,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),(R Z6802 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2692 100),(R Z7526 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z5100 u60 60),Z141,Z141⟩,⟨Z1023,(R Z6240 u88 88),Z1023,Z1023⟩,⟨Z2038,(R Z6978 u28 28),Z2038,Z2038⟩,⟨Z3105,Z7834,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5361 u60 60) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6538,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2274,Z7124,Z2274,Z2274⟩,(R u127 Z3293 127)⟩,⟨⟨Z614,(R Z5745 u60 60),Z614,Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6679,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R Z7427 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3618⟩,⟨⟨(R u79 Z753 79),Z6019,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1864 100),Z6829,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2745 113),(R Z7564 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4059 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5192 u60 60) u62 62),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1090,Z6342,Z1090,Z1090⟩,⟨(R u42 Z2084 42),Z7028,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z5410 u60 60) u86 86),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1427,Z6562,Z1427,Z1427⟩,⟨Z2326,Z7165,Z2326,Z2326⟩,Z3351⟩,⟨⟨(R u79 Z657 79),(R Z5834 u62 62),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1653 u88 88),Z6727,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7486,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3668⟩,⟨⟨(R u79 Z787 79),Z6060,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z6870,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R Z7645 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4935 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u72 72),Z6067,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u102 Z1952 102),Z6881,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2840 127),(R Z7650 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z5200 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,(R Z6358 u88 88),Z1130,Z1130⟩,⟨(R Z2130 u106 106),Z7057,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z507 u106 106),(R (R Z5415 u60 60) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1438,Z6575,Z1438,Z1438⟩,⟨Z2345,Z7305,Z2345,Z2345⟩,Z3373⟩,⟨⟨Z692,(R Z5855 u60 60),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6736 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7494 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5010 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z949,Z6096,Z949,Z949⟩,⟨(R u102 Z1968 102),Z6921,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2883,Z7691,Z2883,Z2883⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z5267 u62 62),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u8 Z1188 8),(R Z6396 u88 88),(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R u42 Z2151 42),(R Z7086 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z550 79),(R Z5498 u62 62),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z6618,Z1492,Z1492⟩,⟨(R u102 Z2394 102),Z7346,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3454⟩,⟨⟨Z716,Z5958,Z716,Z716⟩,⟨(R Z1789 u36 36),(R Z6781 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2680,(R Z7514 u88 88),Z2680,Z2680⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5076 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z991 u18 18) u28 28),Z6150,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,⟨Z2007,(R Z6953 u88 88),Z2007,Z2007⟩,⟨(R u63 Z3037 63),Z7754,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u8 Z365 8),(R Z5316 u86 86),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1236 26),(R Z6480 u28 28),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2237,(R Z7110 u28 28),Z2237,Z2237⟩,(R u127 Z3257 127)⟩,⟨⟨Z601,(R Z5661 u60 60),Z601,Z601⟩,⟨(R u26 Z1517 26),Z6655,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2479,Z7393,Z2479,Z2479⟩,Z3575⟩,⟨⟨(R u79 Z742 79),Z5999,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1853 100),Z6816,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2706 49),(R Z7546 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5140,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6284,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6989,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3117,Z7844,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z446 65),(R Z5370 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6544,Z1370,Z1370⟩,⟨(R u100 Z2285 100),Z7133,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z619 15),(R Z5751 u62 62),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6702,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z7437,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3635⟩,⟨⟨(R u15 Z759 15),Z6031,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1869 100),Z6836,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R (R Z2778 u38 38) u50 50) u62 62),Z7581,(R (R (R Z2778 u38 38) u50 50) u62 62),(R (R (R Z2778 u38 38) u50 50) u62 62)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z906 82),Z6072,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1956 102),(R Z6889 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R Z7670 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5205 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z6364 u88 88),Z1168,Z1168⟩,⟨Z2135,Z7065,Z2135,Z2135⟩,Z3213⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5441 u60 60),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1442 u90 90),Z6587,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2352,(R Z7310 u88 88),Z2352,Z2352⟩,Z3393⟩,⟨⟨Z697,(R Z5859 u62 62),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6743,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7501 u28 28) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5045 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R Z6116 u88 88),Z960,Z960⟩,⟨(R u102 Z1972 102),Z6930,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2907 u88 88),Z7715,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z5299,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u8 Z1192 8),Z6412,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z7090 u88 88),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),(R Z5504 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z6624,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7355,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨Z720,Z5970,Z720,Z720⟩,⟨(R u100 Z1799 100),(R (R Z6794 u28 28) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2685 100),(R Z7518 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5083 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1000 82),Z6156,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2022,(R Z6957 u88 88),Z2022,Z2022⟩,⟨(R u127 Z3051 127),Z7760,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z5326 u62 62) u86 86),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6494,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2242,(R Z7114 u28 28),Z2242,Z2242⟩,(R u127 Z3261 127)⟩,⟨⟨Z605,Z5729,Z605,Z605⟩,⟨Z1542,Z6663,Z1542,Z1542⟩,⟨Z2496,(R Z7400 u88 88),Z2496,Z2496⟩,Z3595⟩,⟨⟨(R u79 Z746 79),Z6004,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1857 100),(R Z6821 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2731 113),(R Z7552 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5147 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1075 u81 81),Z6310,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u100 Z2062 100),Z6998,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u65 Z452 65),(R Z5393 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z6551,Z1382,Z1382⟩,⟨(R Z2291 u106 106),Z7153,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3317⟩,⟨⟨(R u15 Z631 15),Z5825,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1628 u28 28),Z6716,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2537 113),Z7446,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3645⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z6044,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R Z1893 u38 38),Z6844,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7633 u28 28),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R Z4689 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4950 u60 60) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6080,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1960 102),Z6894,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,(R Z7678 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z244,Z5218,Z244,Z244⟩,⟨(R Z1177 u88 88),(R Z6372 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2141 42),Z7071,(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3223⟩,⟨⟨(R u15 Z518 15),Z5461,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1446 u90 90),Z6596,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2377,Z7330,Z2377,Z2377⟩,Z3432⟩,⟨⟨Z705,(R Z5867 u62 62),Z705,Z705⟩,⟨Z1712,(R Z6765 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R (R Z7505 u28 28) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5056 u60 60) u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u81 81),Z6131,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1976 102),Z6936,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2911 u88 88),Z7727,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5305 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u8 Z1196 8),(R Z6450 u28 28),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2212,Z7097,Z2212,Z2212⟩,(R u127 Z3249 127)⟩,⟨⟨Z580,(R (R Z5508 u60 60) u62 62),Z580,Z580⟩,⟨Z1502,Z6639,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7360,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u15 Z726 15),(R Z5984 u28 28),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1845 100),(R Z6798 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2689 100),(R Z7523 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5087 u62 62) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1011 82),Z6164,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2028,(R Z6972 u28 28),Z2028,Z2028⟩,⟨(R u127 Z3062 127),Z7824,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u8 Z378 8),(R (R Z5350 u60 60) u86 86),(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R Z1287 u81 81),Z6534,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2255 42),Z7119,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u63 Z3274 63)⟩,⟨⟨Z611,(R Z5741 u60 60),Z611,Z611⟩,⟨(R (R Z1551 u86 86) u90 90),Z6674,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2503,(R Z7409 u88 88),Z2503,Z2503⟩,Z3615⟩,⟨⟨(R u79 Z750 79),Z6015,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1861 100),(R Z6825 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2739 113),(R Z7557 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5187,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1084,Z6335,Z1084,Z1084⟩,⟨(R u102 Z2070 102),Z7018,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u26 Z471 26),(R Z5405 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1393,Z6558,Z1393,Z1393⟩,⟨Z2316,Z7159,Z2316,Z2316⟩,Z3322⟩,⟨⟨(R u79 Z647 79),(R Z5831 u62 62),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1644,Z6721,Z1644,Z1644⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7472,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3663⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R Z6054 u28 28),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R u102 Z1899 102),Z6865,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),(R Z7639 u28 28),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨Z35,Z4963,Z35,Z35⟩,⟨Z939,Z6090,Z939,Z939⟩,⟨(R u102 Z1964 102),Z6898,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2875,(R Z7683 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R Z272 u38 38),Z5255,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1184,(R Z6383 u88 88),Z1184,Z1184⟩,⟨(R u58 (R u42 Z2146 42) 58),(R Z7082 u88 88),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,Z3227⟩,⟨⟨(R u79 Z539 79),(R Z5486 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1480,Z6607,Z1480,Z1480⟩,⟨Z2384,(R Z7340 u28 28),Z2384,Z2384⟩,Z3437⟩,⟨⟨Z711,(R (R Z5871 u60 60) u62 62),Z711,Z711⟩,⟨Z1765,Z6769,Z1765,Z1765⟩,⟨(R (R (R Z2668 u36 36) u50 50) u60 60),(R (R Z7509 u28 28) u88 88),(R (R (R Z2668 u36 36) u50 50) u60 60),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z5070,Z88,Z88⟩,⟨Z976,Z6140,Z976,Z976⟩,⟨Z2002,(R Z6946 u88 88),Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z7741,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z5311 u62 62),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1200,(R Z6458 u28 28),Z1200,Z1200⟩,⟨Z2223,Z7105,Z2223,Z2223⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z590 u28 28),Z5643,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1508,Z6646,Z1508,Z1508⟩,⟨Z2465,Z7385,Z2465,Z2465⟩,Z3517⟩,⟨⟨(R u15 Z732 15),Z5992,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1849 100),(R Z6803 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2693 100),(R Z7527 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3813⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5101 u62 62),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1046,Z6242,Z1046,Z1046⟩,⟨(R u8 Z2039 8),(R Z6980 u28 28),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z3106,Z7835,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5362 u62 62) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z6539,Z1341,Z1341⟩,⟨Z2275,Z7125,Z2275,Z2275⟩,(R u127 Z3294 127)⟩,⟨⟨Z615,(R Z5746 u62 62),Z615,Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6683,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),(R Z7429 u28 28),(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),Z6022,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1865 100),Z6832,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2753,(R Z7567 u28 28),Z2753,Z2753⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5193 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1091,Z6344,Z1091,Z1091⟩,⟨Z2121,Z7029,Z2121,Z2121⟩,(R u127 Z3162 127)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R (R Z5411 u62 62) u86 86),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1428,Z6563,Z1428,Z1428⟩,⟨Z2327,Z7170,Z2327,Z2327⟩,Z3352⟩,⟨⟨(R u79 Z658 79),(R Z5835 u60 60),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1654 u88 88),Z6728,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2594,(R (R Z7489 u28 28) u88 88),Z2594,Z2594⟩,Z3670⟩,⟨⟨(R u79 Z788 79),Z6062,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),Z6871,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z7646 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4937 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6068,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1953 102),Z6885,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2841 127),(R Z7655 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5202 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1153,(R Z6360 u88 88),Z1153,Z1153⟩,⟨(R Z2131 u106 106),Z7058,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3175⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5416 u62 62) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1439,Z6576,Z1439,Z1439⟩,⟨Z2347,(R Z7307 u88 88),Z2347,Z2347⟩,Z3375⟩,⟨⟨Z694,(R Z5856 u62 62),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z7496 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5011 u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z6106,Z950,Z950⟩,⟨(R u102 Z1969 102),Z6925,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2884,Z7693,Z2884,Z2884⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z5288,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1189,(R Z6404 u28 28),Z1189,Z1189⟩,⟨(R u58 (R u42 Z2152 42) 58),(R Z7087 u88 88),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z551 79),Z5499,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,Z6619,Z1494,Z1494⟩,⟨(R Z2397 u106 106),Z7347,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3455⟩,⟨⟨Z717,Z5959,Z717,Z717⟩,⟨(R u100 Z1796 100),Z6782,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),(R Z7515 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5077 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z6151,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z2009,(R Z6954 u88 88),Z2009,Z2009⟩,⟨(R u127 Z3045 127),Z7755,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5323 u86 86),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1238 26),(R Z6482 u28 28),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2238,(R Z7111 u28 28),Z2238,Z2238⟩,(R u127 Z3258 127)⟩,⟨⟨Z602,(R Z5662 u62 62),Z602,Z602⟩,⟨Z1529,Z6656,Z1529,Z1529⟩,⟨Z2491,Z7395,Z2491,Z2491⟩,Z3578⟩,⟨⟨(R u79 Z743 79),Z6000,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),(R Z6818 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),(R Z7547 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3831⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5144,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6288,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2058 102),Z6990,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3118 u122 122),Z7846,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5371 u60 60) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z6546,Z1371,Z1371⟩,⟨(R u100 Z2286 100),Z7134,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5752 u60 60) u62 62),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6703,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z7441,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3639⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z6032,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u100 Z1870 100),Z6837,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R (R Z2779 u38 38) u50 50) u62 62),Z7584,(R (R (R Z2779 u38 38) u50 50) u62 62),(R (R (R Z2779 u38 38) u50 50) u62 62)⟩,Z4637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4947 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z6074,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1957 102),Z6890,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),(R Z7671 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5206 u60 60) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z6366 u88 88),Z1171,Z1171⟩,⟨(R u42 Z2137 42),Z7066,(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3217⟩,⟨⟨Z512,Z5443,Z512,Z512⟩,⟨(R Z1443 u90 90),Z6591,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u42 Z2355 42),(R Z7314 u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3395⟩,⟨⟨Z702,(R Z5860 u60 60),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7502 u28 28) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5051,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z961,(R Z6122 u28 28),Z961,Z961⟩,⟨(R u102 Z1973 102),(R Z6932 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2908 u88 88),Z7716,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z5300,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1193,Z6423,Z1193,Z1193⟩,⟨Z2191,(R Z7091 u88 88),Z2191,Z2191⟩,(R u63 Z3244 63)⟩,⟨⟨Z562,(R Z5505 u62 62),Z562,Z562⟩,⟨Z1499,Z6631,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7356,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3463⟩,⟨⟨Z721,(R Z5974 u88 88),Z721,Z721⟩,⟨(R u100 Z1800 100),(R Z6795 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2686,(R Z7519 u88 88),Z2686,Z2686⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5084 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z6159,Z1004,Z1004⟩,⟨Z2024,(R Z6959 u28 28),Z2024,Z2024⟩,⟨(R u127 Z3056 127),Z7763,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u8 Z374 8),(R Z5341 u86 86),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6507,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2243 42),(R Z7115 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u127 Z3263 127)⟩,⟨⟨Z606,(R Z5730 u60 60),Z606,Z606⟩,⟨(R (R Z1547 u86 86) u90 90),Z6664,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2497,(R Z7401 u88 88),Z2497,Z2497⟩,Z3596⟩,⟨⟨(R u79 Z747 79),Z6007,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1858 100),(R Z6822 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2732 113),(R Z7553 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3866⟩⟩,⟨⟨⟨Z181,Z5168,Z181,Z181⟩,⟨Z1078,Z6311,Z1078,Z1078⟩,⟨Z2064,Z6999,Z2064,Z2064⟩,Z3122⟩,⟨⟨Z455,(R Z5394 u86 86),Z455,Z455⟩,⟨Z1388,Z6552,Z1388,Z1388⟩,⟨Z2295,Z7155,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u15 Z634 15),(R Z5826 u60 60),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1629 u28 28),(R Z6717 u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7450,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3647⟩,⟨⟨(R u15 Z764 15),(R Z6046 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),Z6845,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R Z7636 u28 28),Z2790,Z2790⟩,(R Z4705 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4951 u62 62) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z6083,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1961 102),Z6895,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2871,(R Z7679 u28 28),Z2871,Z2871⟩⟩,⟨⟨Z247,Z5219,Z247,Z247⟩,⟨(R Z1179 u88 88),(R Z6374 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u58 (R u42 Z2142 42) 58),Z7077,(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,(R Z3224 u122 122)⟩,⟨⟨(R u15 Z519 15),(R Z5462 u60 60),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1468,Z6602,Z1468,Z1468⟩,⟨Z2378,(R Z7332 u28 28),Z2378,Z2378⟩,Z3433⟩,⟨⟨Z708,(R (R Z5868 u60 60) u62 62),Z708,Z708⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6766,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨Z2645,(R (R Z7506 u28 28) u88 88),Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5057 u86 86),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z967 u81 81),Z6132,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1977,Z6941,Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z5307,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1197,(R Z6454 u28 28),Z1197,Z1197⟩,⟨Z2214,Z7100,Z2214,Z2214⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z586 u28 28),Z5605,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1503,Z6640,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7380,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3501⟩,⟨⟨(R u15 Z728 15),Z5986,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1846 100),(R Z6800 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2690 100),(R Z7524 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1012 82),(R Z6238 u88 88),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2029,(R Z6975 u28 28),Z2029,Z2029⟩,⟨(R u127 Z3063 127),Z7825,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u8 Z379 8),(R Z5352 u86 86),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z6535,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R (R Z2267 u36 36) u60 60),Z7121,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,(R u127 Z3291 127)⟩,⟨⟨Z612,(R Z5742 u62 62),Z612,Z612⟩,⟨(R (R Z1552 u86 86) u90 90),Z6675,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2504,(R Z7423 u28 28),Z2504,Z2504⟩,Z3616⟩,⟨⟨(R u79 Z751 79),Z6016,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1862 100),(R Z6826 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2743 113),(R Z7558 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3881⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5190 u60 60),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1085,Z6336,Z1085,Z1085⟩,⟨(R u100 Z2073 100),Z7019,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u42 Z472 42),(R (R Z5406 u60 60) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1425,Z6559,Z1425,Z1425⟩,⟨Z2317,Z7163,Z2317,Z2317⟩,Z3325⟩,⟨⟨(R u79 Z648 79),Z5832,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1645,Z6724,Z1645,Z1645⟩,⟨(R u113 Z2573 113),Z7474,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3665⟩,⟨⟨(R u15 Z768 15),(R Z6056 u28 28),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z6866,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u86 86),(R Z7640 u28 28),(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4905 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4964 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z6091,Z940,Z940⟩,⟨(R u102 Z1965 102),Z6899,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2878,(R Z7685 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z282 102),(R Z5256 u60 60),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u8 Z1185 8),(R Z6390 u88 88),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R u42 Z2147 42),(R (R Z7083 u28 28) u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R Z3228 u122 122)⟩,⟨⟨(R u79 Z543 79),Z5495,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1481,Z6608,Z1481,Z1481⟩,⟨(R u102 Z2388 102),(R Z7341 u28 28),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3439⟩,⟨⟨Z713,(R (R Z5872 u60 60) u62 62),Z713,Z713⟩,⟨(R Z1786 u36 36),Z6773,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u50 50),(R (R Z7510 u28 28) u88 88),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5071 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z977,Z6143,Z977,Z977⟩,⟨Z2003,(R (R Z6947 u28 28) u88 88),Z2003,Z2003⟩,⟨(R u113 Z2958 113),Z7749,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z5312 u60 60) u62 62),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u8 Z1201 8),(R Z6472 u28 28),(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2224,(R Z7107 u28 28),Z2224,Z2224⟩,(R u127 Z3254 127)⟩,⟨⟨Z593,(R Z5650 u60 60),Z593,Z593⟩,⟨(R u26 Z1511 26),Z6647,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2476,Z7386,Z2476,Z2476⟩,Z3524⟩,⟨⟨(R u15 Z735 15),Z5994,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1850 100),(R Z6804 u88 88),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2695,(R Z7528 u88 88),Z2695,Z2695⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5135,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1048,(R Z6246 u28 28),Z1048,Z1048⟩,⟨(R u8 Z2040 8),Z6982,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z3107,Z7837,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z437 65),(R Z5365 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1364 u28 28),Z6540,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2276 100),Z7126,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3295 127)⟩,⟨⟨Z616,Z5747,Z616,Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6684,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z7430 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3620⟩,⟨⟨(R u79 Z755 79),Z6023,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1866 100),Z6833,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2757,(R Z7571 u28 28),Z2757,Z2757⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5195 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1092,(R Z6350 u88 88),Z1092,Z1092⟩,⟨Z2122,Z7034,Z2122,Z2122⟩,(R u127 Z3163 127)⟩,⟨⟨Z486,(R Z5412 u86 86),Z486,Z486⟩,⟨Z1429,Z6564,Z1429,Z1429⟩,⟨Z2342,Z7296,Z2342,Z2342⟩,Z3357⟩,⟨⟨(R u79 Z659 79),(R Z5836 u62 62),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1655,Z6729,Z1655,Z1655⟩,⟨(R u49 Z2597 49),(R Z7490 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨(R u79 Z790 79),Z6063,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1917,Z6875,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R Z7647 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4919 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26672 ok26672)
