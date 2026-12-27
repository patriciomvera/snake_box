import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007727) (lf 7748515293456293724172) (lf 57349)) (node (lf 4362346525) (lf 1117024657037197347) (lf 1044953867785797712) (lf 4362346525)) (node (lf 57729796874309) (lf 1080981565829988392) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 1135043453861691476) (lf 1892581) (lf 1892581))) (node (node (lf 5033385995) (lf 3277077) (lf 7969876226739257507860) (lf 5033385995)) (node (lf 11745419407) (lf 864793387331960848) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 1080983764853276716) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3547567) (lf 7969822195638356869162) (lf 10134659219)) (node (lf 101717107957927) (lf 918820090991181852) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076883) (lf 1116991671688134708) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378251) (lf 3342701) (lf 8117477220718175928376) (lf 1946378251)) (node (lf 1564859) (lf 109955994976296) (lf 1564859) (lf 1564859)) (node (lf 51133398278219) (lf 963875879145603136) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 7453313342881852227592) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 873778601320824964) (lf 1958111) (lf 1044912086343876620) (lf 873778601320824964)) (node (lf 15302295684) (lf 100059182333968) (lf 1098997064119713880) (lf 15302295684)) (node (lf 128107668906181) (lf 900818886352863276) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1004403881100640264) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3227943) (lf 8560235087493820203028) (lf 15944059559941)) (node (lf 32439284441139) (lf 927851479636181008) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920481182758518798) (lf 7600977388355065577518) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68726792478765) (lf 1004421475568648234) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981046450943836164) (lf 3244363) (lf 7231952437086679138354) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 7600869292068403839004) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327672045637) (lf 9150449851752004452406) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 1004423677678944344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944730714125) (lf 3449251) (lf 1044936275868319800) (lf 15944730714125)) (node (lf 1630403) (lf 918833285130780712) (lf 1630403) (lf 1630403)) (node (lf 138003407855771) (lf 981894675970031688) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641107641) (lf 891787500258377736) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221666949) (lf 17249050817) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 57728185999399) (lf 109955994976272) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 1135007169977434156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 1004410478438940684) (lf 15638257831) (lf 15638257831))) (node (node (lf 112160656171140) (lf 3359023) (lf 7305712385186817523750) (lf 112160656171140)) (node (lf 1482805) (lf 1080977167783411728) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9150422829054728552500) (lf 5436448841) (lf 5436448841)) (node (lf 7449960495) (lf 1004411580903374904) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237139) (lf 3424597) (lf 9002902918560800620594) (lf 1237139)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 7527136375461634375738) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9298276040563618513076) (lf 630578719991365640) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 121506840682637) (lf 3473791) (lf 107759387934788) (lf 121506840682637)) (node (lf 1026932878448541828) (lf 918836583665713192) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6241820701) (lf 9150512914241415659596) (lf 6241820701) (lf 6241820701)) (node (lf 8255266907) (lf 6789068428839538032652) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 8560090972305744085012) (lf 11208417415)) (node (lf 102266259726474) (lf 900818886352863248) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928820162635) (lf 1135017065582231596) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820872) (lf 1004413777510744084) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 44531361882121) (lf 3522871) (lf 9002902911963730853926) (lf 44531361882121)) (node (lf 134702322573461) (lf 85764860084252) (lf 134702322573461) (lf 134702322573461)) (node (lf 63228026216531) (lf 9150485879449511854132) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856913489) (lf 1044957722250641476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563942549) (lf 3473761) (lf 9003056040948131495986) (lf 14563942549)) (node (lf 16980074677) (lf 8855364982673246896156) (lf 16980074677) (lf 16980074677)) (node (lf 5973401685) (lf 9298239979323086733370) (lf 5973401685) (lf 5973401685)) (node (lf 16712130775) (lf 6789167505832317108232) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 98960543219756) (lf 1098986069003436100) (lf 1319063)) (node (lf 7896134315035445444742) (lf 1117002666804314152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827023) (lf 1135020364117213262) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 801717704855011340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 90119) (lf 2105595) (lf 882782500026875916) (lf 90119)) (node (lf 532513) (lf 837755296490422288) (lf 127550597431376) (lf 532513)) (node (lf 57729259970569) (lf 1117024657037197352) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 9298276037806919712880) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3391773) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 131403384971431) (lf 1116994970222805008) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 1135039055815114796) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960523) (lf 972882534013272102) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013723795) (lf 3260741) (lf 882798990822244394) (lf 12013723795)) (node (lf 135801968320663) (lf 981870486713892892) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995625029) (lf 9298122882434240004148) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 122609640030288) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 3441009) (lf 1044936275599687736) (lf 6107389979)) (node (lf 1441187619047669792) (lf 117653515894824) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 67626072694859) (lf 7600977402648716738632) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643491687329514818043960) (lf 8117396129536604045320) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630585349) (lf 8658067577) (lf 8117540246923703418892) (lf 4630585349)) (node (lf 56628540153895) (lf 112155286634512) (lf 1099005860212736104) (lf 56628540153895)) (node (lf 1044953874296258756) (lf 963869282075574316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007269) (lf 122604673957896) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 3424553) (lf 972858890620960788) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1117002666804314128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998051014) (lf 981880382318870574) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930605) (lf 1099000916034355242) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645553156100) (lf 3359055) (lf 8117396152626348228658) (lf 10182981059645553156100)) (node (lf 66524816023593) (lf 9150395794262824747036) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632900) (lf 8855337975369133785142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 1044957723861254236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127537679366701088780) (lf 3219847) (lf 7969885260326791331908) (lf 85837127537679366701088780)) (node (lf 46734412161093) (lf 1116991671687872552) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 8855401035659521736776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360920) (lf 1044909887320621064) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 747678909252026388) (lf 1543577607)) (node (lf 1333122668064743462) (lf 117653515894800) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 113813212455051) (lf 900825483422728236) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577781927) (lf 1004421473555382284) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3506479) (lf 9002812839971183280166) (lf 5301739535)) (node (lf 64325255864341) (lf 119852807913488) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 7600923348458071916596) (lf 5436448785) (lf 5436448785)) (node (lf 16175194343) (lf 972882535221231672) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 3424599) (lf 97863783284786) (lf 12282159251)) (node (lf 12550824091) (lf 8855337961075482624028) (lf 12550824091) (lf 12550824091)) (node (lf 119311441748119) (lf 8855337977568157040698) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982748852) (lf 6567707497755597504520) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14832345237) (lf 98960543219728) (lf 8560235113882099269700) (lf 14832345237)) (node (lf 47834057990151) (lf 900825483422728232) (lf 47834057990151) (lf 47834057990151)) (node (lf 68725718556701) (lf 1117004865827668044) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 8559955859918876213260) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 22541129293831) (lf 3326217) (lf 7305739396888977145876) (lf 22541129293831)) (node (lf 59926403964941) (lf 963869282075574288) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 1117004865827602476) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 1004423673115541524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035389073414974177288) (lf 3391803) (lf 1098969576328790054) (lf 10035389073414974177288)) (node (lf 12416622741) (lf 900805692213231644) (lf 12416622741) (lf 12416622741)) (node (lf 102158438002440724053245970) (lf 8855355988668131672116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 1099000917779185732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416458889) (lf 3162467) (lf 882806687403638840) (lf 12416458889)) (node (lf 16980123805) (lf 1080949679992766492) (lf 16980123805) (lf 16980123805)) (node (lf 66526426882121) (lf 8855337980866691924032) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 8560054936911655288840) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 131948912074796) (lf 1098987168514834502) (lf 1269911)) (node (lf 1646665) (lf 981896874993221672) (lf 1646665) (lf 1646665)) (node (lf 1585317652275527712) (lf 9298140911126400680014) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 139105067245789) (lf 7231952416195958210572) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1106053) (lf 2105535) (lf 8560181039900245147660) (lf 1106053)) (node (lf 319523) (lf 85767544340496) (lf 9002984000946279481426) (lf 319523)) (node (lf 99135754527527676485877768) (lf 900815587817930796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1089999768121016514) (lf 122608834625599) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11476885643) (lf 3359007) (lf 9002920916466635718676) (lf 11476885643)) (node (lf 16174817455) (lf 927847081589604368) (lf 16174817455) (lf 16174817455)) (node (lf 112713499443340) (lf 819750795330633774) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943819) (lf 1044957720237375526) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3211591) (lf 8560181056392919564330) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 9150666023434607001652) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 7248412735) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 3539313) (lf 8117513249515194957880) (lf 14698127515)) (node (lf 1581241) (lf 138546786959400) (lf 1581241) (lf 1581241)) (node (lf 12765696388745191309338) (lf 8855355999663247949896) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775554745) (lf 7305793433487435923464) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9463472261) (lf 8658034801) (lf 990868891083964428) (lf 9463472261)) (node (lf 100617059360903) (lf 119852807553040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 1135006070465789996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986815079) (lf 1044957718224109576) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136196747268) (lf 3195179) (lf 9003056024455457079316) (lf 81000834017453136196747268)) (node (lf 133602945179827) (lf 963882476215304208) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 7084369478396991160372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 122607492530226) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147990677) (lf 3539279) (lf 7305793456577180106802) (lf 12147990677)) (node (lf 12953526455) (lf 7600878299267658596380) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400518164) (lf 918834385179476022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676543674628493180980) (lf 1099005867393450088) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478164982626875768844) (lf 3416479) (lf 909834882237677636) (lf 10478164982626875768844)) (node (lf 97926681115941660810297348) (lf 900819985864507432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241869901) (lf 9150566955237920948296) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302006923448) (lf 8117540244724680163336) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4764917767) (lf 3227907) (lf 765693305882492948) (lf 4764917767)) (node (lf 1400875) (lf 810743593928343568) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 1080969471201902636) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129454243881) (lf 1099000914021089292) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892706443) (lf 3227955) (lf 828753598149492774) (lf 13892706443)) (node (lf 12416622771) (lf 1080981565829988368) (lf 12416622771) (lf 12416622771)) (node (lf 62127843385361) (lf 8855301945472603127860) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 122607895412792) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 3211609) (lf 8560235103986494619698) (lf 14429905047)) (node (lf 16845856923) (lf 918820091528314908) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164759) (lf 927843783457488954) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 666607517010395144) (lf 8121147479) (lf 8121147479))) (node (node (lf 270359) (lf 918820090991108124) (lf 8560262135479863541828) (lf 270359)) (node (lf 118211393167559) (lf 1080969471201902632) (lf 118211393167559) (lf 118211393167559)) (node (lf 139103053652125) (lf 8855419052257054507084) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152082650513412) (lf 3326221) (lf 7969822183543728963604) (lf 9740205152082650513412)) (node (lf 164933992292364) (lf 1135006070465789968) (lf 164933992292364) (lf 164933992292364)) (node (lf 51132727140421) (lf 1117005965339246636) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 1099000914557960212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3522875) (lf 1098969576329019430) (lf 1204243)) (node (lf 16443154581) (lf 1116978477548240924) (lf 16443154581) (lf 16443154581)) (node (lf 120410953375891) (lf 7896134304032744914996) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194345) (lf 1004421477447696454) (lf 16175194345) (lf 16175194345))) (node (node (lf 828750302433935496) (lf 3342691) (lf 8560172056890246201400) (lf 828750302433935496)) (node (lf 138551351525532) (lf 9150666010240467468316) (lf 138551351525532) (lf 138551351525532)) (node (lf 8120901705) (lf 918839882737614912) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 7305712368694143107080) (lf 2039929) (lf 2039929))) (node (node (lf 1237135) (lf 1135006070465789987) (lf 1098987168515063878) (lf 1237135)) (node (lf 40136939708425) (lf 113255335444520) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 1080981565829988436) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 7969822179145682452492) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 1138823) (lf 2056383) (lf 909804097791148044) (lf 1138823)) (node (lf 1474692) (lf 1116978477548142608) (lf 1098993765584830546) (lf 1474692)) (node (lf 110514274869385) (lf 1080959575597105196) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 860278797419986952) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3490079) (lf 81371108868116) (lf 1155085)) (node (lf 16107700398) (lf 1080969471201902608) (lf 16107700398) (lf 16107700398)) (node (lf 1695823) (lf 9150449847353957941294) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1004403883382341674) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190509587) (lf 3424585) (lf 1098971775352045610) (lf 46731190509587)) (node (lf 31339772813353) (lf 6862999529118679597084) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076821) (lf 7379562420672666271798) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159669) (lf 1004423677276291154) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14698111115) (lf 3252619) (lf 972878681830260792) (lf 14698111115)) (node (lf 581699) (lf 1135002771930857512) (lf 581699) (lf 581699)) (node (lf 138003542139083) (lf 8855365006862502707272) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283609) (lf 882780301003620360) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 10000375941) (lf 8657969217) (lf 1098955282677858316) (lf 10000375941)) (node (lf 126455515504774) (lf 98959536521232) (lf 126455515504774) (lf 126455515504774)) (node (lf 58829979639883) (lf 100061195714604) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 860278797688422412) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771370446980) (lf 3326251) (lf 765703201487142950) (lf 85771370446980)) (node (lf 1089973376620331187) (lf 1135019264605519888) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 44535523123217) (lf 7084387492795500675124) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211047) (lf 122607492759602) (lf 7584211047) (lf 7584211047))) (node (node (lf 3691175955) (lf 3227987) (lf 9002893911361545863218) (lf 3691175955)) (node (lf 136902151184565) (lf 837755298235498524) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426915254343) (lf 981884780365381686) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 6567671468958578475016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572230797) (lf 3539325) (lf 945863679390908484) (lf 121506572230797)) (node (lf 1026932878649893058) (lf 1080963973643681832) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 51133398294557) (lf 927853679062138956) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 9003056017858387312648) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 7231925398996240449556) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 1135002771930857488) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 109956800512044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 1004400583371014164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837190347636870) (lf 3359031) (lf 7969876236634862157862) (lf 927837190347636870)) (node (lf 12148170901) (lf 1135026961187029008) (lf 12148170901) (lf 12148170901)) (node (lf 50033618231379) (lf 900818887158333492) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 122608700489796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416376969) (lf 3318163) (lf 9002983983354093436978) (lf 12416376969)) (node (lf 12953542837) (lf 9150503880653881835548) (lf 12953542837) (lf 12953542837)) (node (lf 9076798002144061571222) (lf 1135009369000935482) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 6272640657369000624136) (lf 7986667575) (lf 7986667575))) (node (node (lf 188431) (lf 98960543219752) (lf 990899677409542212) (lf 188431)) (node (lf 118210990497927) (lf 927851479636181032) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135028616763637916) (lf 963883575726997582) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9298289549712696230074) (lf 9002758782482003574796) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 109960357789828) (lf 3457297) (lf 9002839851673342902292) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 100061195714576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132727140365) (lf 136347495596076) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461640) (lf 860288695038050342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570207763) (lf 3440961) (lf 8560090984400371990570) (lf 5570207763)) (node (lf 65424633258007) (lf 819740897712635932) (lf 65424633258007) (lf 65424633258007)) (node (lf 981902380672499858) (lf 9298086853637220974644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 972878685320429704) (lf 3309929) (lf 7969885253729721565240) (lf 972878685320429704)) (node (lf 516155) (lf 98959536521256) (lf 516155) (lf 516155)) (node (lf 16711885015) (lf 927847081992372288) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122665) (lf 8560090965708674318344) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1826959) (lf 1117004865827602467) (lf 990902975944425546) (lf 1826959)) (node (lf 57730333745223) (lf 119852807913512) (lf 57730333745223) (lf 57730333745223)) (node (lf 843811) (lf 1117012562409111636) (lf 843811) (lf 843811)) (node (lf 1056891) (lf 9002839847275296391180) (lf 1056891) (lf 1056891)))))) (node (node (node (node (node (lf 90117) (lf 1007679) (lf 7969876222341210996748) (lf 90117)) (node (lf 270365) (lf 85764591550480) (lf 1098997064119550032) (lf 270365)) (node (lf 44535120437257) (lf 1117010363385823272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 9150666042126304673878) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3293461) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 16040452263) (lf 918836583665713168) (lf 16040452263) (lf 16040452263)) (node (lf 59929625468941) (lf 1117012562409111596) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255283307) (lf 1004413778718703654) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3178821) (lf 8560118005998136262698) (lf 10403094675)) (node (lf 101717107859607) (lf 927827290380140572) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 1135006070466052148) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 1044957722653294666) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 3285391) (lf 909828287046959160) (lf 3959660571)) (node (lf 1564855) (lf 112155286667304) (lf 1564855) (lf 1564855)) (node (lf 51133398278171) (lf 1080969471202066496) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943320) (lf 828737103596027912) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1089541) (lf 1958079) (lf 76973062357004) (lf 1089541)) (node (lf 1368103) (lf 102258474024976) (lf 1044956067077619804) (lf 1368103)) (node (lf 119310502109321) (lf 918833285130780716) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 1004410478170505224) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3309863) (lf 9002956945263654748180) (lf 24740957921293)) (node (lf 30240126951443) (lf 109956800512016) (lf 30240126951443) (lf 30240126951443)) (node (lf 12322920480632667160590) (lf 918829987132964910) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727060930661) (lf 1004423674591936554) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645553156114) (lf 3260747) (lf 828760193340211250) (lf 10182981059645553156114)) (node (lf 35737953542185) (lf 810733700471226396) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995510293) (lf 7527172402059630149686) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306045013) (lf 1044957723592818776) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 51129505521677) (lf 3506553) (lf 9003056044246666379320) (lf 51129505521677)) (node (lf 1663171) (lf 98961684070440) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 1080973869248577608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 9002902895471056437256) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1613957) (lf 17249018097) (lf 747678907372978196) (lf 1613957)) (node (lf 57727112241161) (lf 112155286667280) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233316286277107722) (lf 900822184887795756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911047) (lf 1004411577950584844) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3408175) (lf 801731998506172454) (lf 1171471)) (node (lf 31339638579221) (lf 1117005965339246608) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418185) (lf 9297996781644673400884) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 1004413779926663224) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237127) (lf 3490133) (lf 9002920932959310135346) (lf 1237127)) (node (lf 11585104751532957909018) (lf 7527172387765978988572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12618104419557713690646) (lf 7600923351756606799930) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135043461982863540) (lf 7748263089678137262088) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14832378013) (lf 3506559) (lf 1098986069003206724) (lf 14832378013)) (node (lf 1630279) (lf 102260219002920) (lf 1630279) (lf 1630279)) (node (lf 8389369933) (lf 963882476215369804) (lf 8389369933) (lf 8389369933)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355901063) (lf 3227913) (lf 801722104780570644) (lf 13355901063)) (node (lf 128655344124075) (lf 918833285130780688) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535388921869) (lf 927853678659469356) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820840) (lf 122605479264276) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44532435656713) (lf 3178809) (lf 972868784883367974) (lf 44532435656713)) (node (lf 1515701) (lf 810733698323644444) (lf 1515701) (lf 1515701)) (node (lf 50033618214931) (lf 9298059832039456702516) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186217) (lf 107759387836479) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416360585) (lf 3490145) (lf 1098976173398786098) (lf 12416360585)) (node (lf 16980074653) (lf 9298086840443081441308) (lf 16980074653) (lf 16980074653)) (node (lf 66526426882133) (lf 7527172407557188288576) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 5637505059) (lf 972886377069412422) (lf 1319055)) (node (lf 8486430125394151096454) (lf 1135017065582231592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6241853521) (lf 8855401038958056620110) (lf 6241853521) (lf 6241853521)) (node (lf 14020102025499227619420) (lf 7748434228663000907788) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 155655) (lf 2105591) (lf 9002893890470824935436) (lf 155655)) (node (lf 1319069) (lf 864776894657298448) (lf 1099005860212703312) (lf 1319069)) (node (lf 57730333810761) (lf 1135039055815114792) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 122605479125012) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3473693) (lf 891794095449096212) (lf 13624254603)) (node (lf 131403384971407) (lf 1135009369000722448) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1135043453861691436) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 1004421475300212774) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161207443) (lf 3293509) (lf 8560172049193664806954) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1080949679992438812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045651) (lf 8855419039062914973748) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 122610042732624) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 3457393) (lf 101162318168120) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 119852807585832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12765696388745191374922) (lf 918844280784126024) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643749955258445145505848) (lf 8560117987306438590472) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1409392645) (lf 8658067569) (lf 8560262104693537964044) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 113254932480016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 972888033719779464) (lf 981883680853491756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1876165) (lf 1004418174752014344) (lf 1876165) (lf 1876165))) (node (node (lf 81000833945388945089052676) (lf 3457321) (lf 9002983966861419020308) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 1135017065582231568) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999912930287337614) (lf 1080959575597416494) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722466349) (lf 1004403883919212594) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537312403) (lf 3440975) (lf 8560118010396182773810) (lf 10537312403)) (node (lf 11511056563710617616424) (lf 9297969746852769595420) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 102762089264516544363790356) (lf 9150485880549023481910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389332) (lf 122610311331932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10478164982626875818004) (lf 3309947) (lf 8560181070686570725444) (lf 10478164982626875818004)) (node (lf 97926681115943860034904130) (lf 1135006070465789992) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224371956382669815962) (lf 9150548940839411433544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 74774039101448) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 9002758786880050085908) (lf 2617319431)) (node (lf 1333122667058085896) (lf 131948911886352) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 129207314784459) (lf 918839882200645676) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 1004423672578670604) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3522863) (lf 7231952430489609371686) (lf 5301723147)) (node (lf 1387172460663054386) (lf 131948912214032) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 62127843418129) (lf 864790090139303988) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 1004421476508172344) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429642899) (lf 3473751) (lf 1098976173398556722) (lf 14429642899)) (node (lf 16845856947) (lf 9150485866255372320796) (lf 16845856947) (lf 16845856947)) (node (lf 135804250415303) (lf 9298059835337991585850) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 109955994902544) (lf 945863681135755332) (lf 14832345229)) (node (lf 56630687883271) (lf 918839882200645672) (lf 56630687883271) (lf 56630687883271)) (node (lf 139103053766861) (lf 1135019264605585484) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 40134926016521) (lf 3178765) (lf 7453313349478921994260) (lf 40134926016521)) (node (lf 164929764409356) (lf 981883680853491728) (lf 164929764409356) (lf 164929764409356)) (node (lf 59929625469003) (lf 1135019264605519916) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789404873) (lf 1044957719029415956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389081661512728588) (lf 3440955) (lf 9002956955159259398182) (lf 10035389081661512728588)) (node (lf 16443187381) (lf 918820090991149084) (lf 16443187381) (lf 16443187381)) (node (lf 102158438020455122562727954) (lf 9150503893848021368884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242064) (lf 1004413780866187334) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14563942537) (lf 3228003) (lf 7748515317645549535288) (lf 14563942537)) (node (lf 16980025501) (lf 1116978477548601372) (lf 16980025501) (lf 16980025501)) (node (lf 5973385289) (lf 9150485886046581620800) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 9002776794681489833992) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 136347495268387) (lf 8560262136579375169606) (lf 1269903)) (node (lf 44535120453701) (lf 1080976068271767592) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585337443753328672) (lf 9150666037728258162766) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 16980599029) (lf 7305739392490930634764) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1138821) (lf 2056439) (lf 9002902897670079692812) (lf 1138821)) (node (lf 352291) (lf 963856087935844368) (lf 8560280157574954451026) (lf 352291)) (node (lf 99135754527527676485861384) (lf 918829986595848236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 122609103093823) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3408159) (lf 945837291111841812) (lf 13624369291)) (node (lf 1573038) (lf 105558753935376) (lf 1573038) (lf 1573038)) (node (lf 120960038027404) (lf 837765193840148526) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943787) (lf 122606687453222) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 9002920928561263624234) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7527055294175667142684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 9298239976024551850036) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 14966161488) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 3195253) (lf 9002956965054864048184) (lf 12550627475)) (node (lf 1581217) (lf 918829986595848232) (lf 1581217) (lf 1581217)) (node (lf 121510733439179) (lf 9150503904843137646664) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456473) (lf 882780299124572168) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 10000343173) (lf 1056889) (lf 9003001976861882023948) (lf 10000343173)) (node (lf 127005875364007) (lf 131948911853584) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296242312) (lf 864791188308672556) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047274567) (lf 122604674187272) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136398098436) (lf 3244331) (lf 1098959680724369428) (lf 81000834017453136398098436)) (node (lf 133603213631667) (lf 981896874993221648) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 7379517383576880857140) (lf 5436465229) (lf 5436465229)) (node (lf 110016824868412175078228012) (lf 1004418177570586674) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925125) (lf 3211601) (lf 882803388868755506) (lf 12147925125)) (node (lf 136902151184567) (lf 819740899725983772) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761367) (lf 9150503894947532996662) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 134155384815724) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86322065875085) (lf 3441021) (lf 8117477227315245695044) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 918834384642424872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369947) (lf 9150666034429723279432) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 9002983960264349253640) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8560054943508725055508) (lf 4765048839)) (node (lf 32438747504683) (lf 918829986595848208) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 1116998268757737516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 860278798225293332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222791) (lf 3309875) (lf 9002839861568947552294) (lf 11745222791)) (node (lf 12416622771) (lf 1117010363385823248) (lf 12416622771) (lf 12416622771)) (node (lf 7583965201) (lf 9150449850652492824628) (lf 7583965201) (lf 7583965201)) (node (lf 16040911055) (lf 1099000916973879352) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659209) (lf 3359067) (lf 945853785531105330) (lf 10134659209)) (node (lf 102816351084699) (lf 7896125283639350624284) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 8855364999165921312826) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 7748299118475156291592) (lf 8121147447) (lf 8121147447))) (node (node (lf 270351) (lf 918820090991370268) (lf 972885278900027460) (lf 270351)) (node (lf 127007486189767) (lf 1116998268757737512) (lf 127007486189767) (lf 127007486189767)) (node (lf 138553297944780) (lf 9298140910026889052236) (lf 138553297944780) (lf 138553297944780)) (node (lf 16846250203) (lf 747674509326467084) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740205152083120300036) (lf 3375377) (lf 8117396136133673811988) (lf 9740205152083120300036)) (node (lf 1433647) (lf 864791188308672528) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1135020364117164076) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 860280998456541222) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3350935) (lf 6789203553321033809962) (lf 1543675923)) (node (lf 16443154581) (lf 1134992876326158364) (lf 16443154581) (lf 16443154581)) (node (lf 133605092909203) (lf 8043708256622689763380) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952553) (lf 1004423676470984774) (lf 17248952553) (lf 17248952553))) (node (node (lf 972865490509791368) (lf 3178857) (lf 882806689282687032) (lf 972865490509791368)) (node (lf 138550948823196) (lf 9298239962830412316700) (lf 138550948823196) (lf 138550948823196)) (node (lf 12691900403601495457864) (lf 8855355995265201438784) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440393833) (lf 801715505831755784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1564823) (lf 1135006070465912884) (lf 990902974870585418) (lf 1564823)) (node (lf 48933703852103) (lf 1080977167783411752) (lf 48933703852103) (lf 48933703852103)) (node (lf 942181) (lf 1117010363385823316) (lf 942181) (lf 942181)) (node (lf 17249050845) (lf 8117396131735627300876) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1204359) (lf 2023663) (lf 9002920912068589207564) (lf 1204359)) (node (lf 1867956) (lf 1134992876326060048) (lf 9003002018643323879512) (lf 1867956)) (node (lf 128107668906183) (lf 819754091852234796) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3522847) (lf 1098959680724140052) (lf 15944059559947)) (node (lf 16107700398) (lf 1116998268757737488) (lf 16107700398) (lf 16107700398)) (node (lf 44535523139655) (lf 7527172397661583638574) (lf 44535523139655) (lf 44535523139655)) (node (lf 1126030764498567338) (lf 1004410480452206634) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46731190509573) (lf 3457353) (lf 9003001993354556440618) (lf 46731190509573)) (node (lf 66524279136309) (lf 7084360458003596869660) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327403610181) (lf 7527136373262611120182) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 1044957723190165586) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14698373275) (lf 3277175) (lf 9002983986652628320312) (lf 14698373275)) (node (lf 614467) (lf 819754091852234792) (lf 614467) (lf 614467)) (node (lf 121510733373595) (lf 9150512912042392404040) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 9002893888271801679880) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1155205) (lf 1056833) (lf 6272640663966070390804) (lf 1155205)) (node (lf 126456052375686) (lf 100059182366736) (lf 126456052375686) (lf 126456052375686)) (node (lf 50033081278475) (lf 963870381587218476) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 1004393985764278284) (lf 16040927463) (lf 16040927463))) (node (node (lf 112159649513604) (lf 3391789) (lf 8560054953404329705510) (lf 112159649513604)) (node (lf 1089971177462849682) (lf 113255335444496) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965263) (lf 7379535397975390371892) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838659603) (lf 3277139) (lf 891810588123512882) (lf 5838659603)) (node (lf 16711622837) (lf 8855274910680699322396) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 1080963973643927606) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 6789032397843495747592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345243) (lf 3359103) (lf 972885277557784644) (lf 14832345243)) (node (lf 918844288368394372) (lf 1116992771199516712) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68725718605853) (lf 7896134317226884448332) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1098953083654602760) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 801722102901522452) (lf 13355786375)) (node (lf 102816082649227) (lf 819754091852234768) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 963880277192015916) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 1004403881905946644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3424567) (lf 8117450189224807006246) (lf 9346855575561)) (node (lf 16443154611) (lf 1117024657037197328) (lf 16443154611) (lf 16443154611)) (node (lf 63227757764691) (lf 7896107282434980642868) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 14563860617) (lf 3375457) (lf 8560280139982768406578) (lf 14563860617)) (node (lf 12953542813) (lf 9298077833243826683932) (lf 12953542813) (lf 12953542813)) (node (lf 9076798002144061472918) (lf 8855401027962940342330) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113038991888536552793096246) (lf 6789149491433807593480) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 516111) (lf 131948911853603) (lf 9003002007648207601732) (lf 516111)) (node (lf 127008023109831) (lf 109956800512040) (lf 127008023109831) (lf 127008023109831)) (node (lf 138553297830044) (lf 981897974504915022) (lf 138553297830044) (lf 138553297830044)) (node (lf 2072701) (lf 6789167508031340363788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138699) (lf 3490065) (lf 7305793440084505690132) (lf 1138699)) (node (lf 11745452199) (lf 1080963973643681808) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 138546787287084) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 1004403883113906214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 3473729) (lf 9002812842170206535722) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 837755296490553372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089988771729391762) (lf 963869282075836468) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 122609103142986) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878685320413320) (lf 3178861) (lf 8560181064089500958776) (lf 972878685320413320)) (node (lf 516151) (lf 100059182366760) (lf 516151) (lf 516151)) (node (lf 16711885001) (lf 7896134310629814681664) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077785) (lf 9002812823478508863496) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191210140627507527822) (lf 1135019264605519907) (lf 1098989367538319434) (lf 8191210140627507527822)) (node (lf 48933166964745) (lf 131948912214056) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 1135026961187029076) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 7305793435686459179020) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 155653) (lf 974959) (lf 8117450174931155845132) (lf 155653)) (node (lf 4362346513) (lf 85764859985936) (lf 1044956066809086032) (lf 4362346513)) (node (lf 57730333745221) (lf 1080983764853276712) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 9150666044325327929434) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3326229) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 16040452239) (lf 102260219002896) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849541) (lf 1135026961187029036) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742795) (lf 122606687223846) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3195205) (lf 9002839863767970807850) (lf 12013707411)) (node (lf 135802102669479) (lf 85767544471580) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 8855401024664405458996) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 122609103372362) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 3375473) (lf 972878680488017976) (lf 6107144219)) (node (lf 1564847) (lf 113254932512808) (lf 1564847) (lf 1564847)) (node (lf 67626206978123) (lf 1116998268757901376) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 7748461248061741924360) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 872488965) (lf 9445859000902036996286) (lf 1098955282677628940) (lf 872488965)) (node (lf 30239724216359) (lf 105557411561488) (lf 9003056064037875679324) (lf 30239724216359)) (node (lf 128106595131529) (lf 927840484519739436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 1004411577682149384) (lf 1908965) (lf 1908965))) (node (node (lf 42333143965709) (lf 3326247) (lf 8117540251321749930004) (lf 42333143965709)) (node (lf 63225878470707) (lf 981894675969933328) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717255) (lf 927837186387722286) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722662957) (lf 1044957720505810986) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10182981059645083369476) (lf 3293515) (lf 7748461271151486107698) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 8043591149838238384156) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327672045589) (lf 7600959378354602573878) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306044981) (lf 122610042896472) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 51129237020685) (lf 3539321) (lf 1098979471933669432) (lf 51129237020685)) (node (lf 1728707) (lf 981883680853491752) (lf 1728707) (lf 1728707)) (node (lf 8191345281055680184474) (lf 1117002666804412488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 9002920909869565952008) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1105927) (lf 17249018049) (lf 7748380189865518874644) (lf 1105927)) (node (lf 57728185999369) (lf 113254932512784) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 102260219002924) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 122604942393356) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973575) (lf 3440943) (lf 7748434242956652068902) (lf 1140973575)) (node (lf 64325255864371) (lf 1135020364117164048) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535388905489) (lf 7379562419573154644020) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449731119) (lf 122607895183416) (lf 7449731119) (lf 7449731119))) (node (node (lf 1499287) (lf 3359063) (lf 945853783786258482) (lf 1499287)) (node (lf 11585104751532957843482) (lf 7600959364060951412764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311441748167) (lf 9150449853951027707962) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 8559919828922833928200) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537312397) (lf 3539327) (lf 7969939303522319876164) (lf 10537312397)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241755165) (lf 981896874993287244) (lf 6241755165) (lf 6241755165)) (node (lf 114248065300118170422165562) (lf 666609716033650700) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 13356032135) (lf 3260681) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 128654538793098) (lf 927840484519739408) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132458688581) (lf 112155823800364) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807456308923179341512744) (lf 1004418175557320724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035172900632860393480) (lf 3277113) (lf 1044926379995037734) (lf 10035172900632860393480)) (node (lf 12416622741) (lf 819740897712603164) (lf 12416622741) (lf 12416622741)) (node (lf 63228026183699) (lf 918833285667848244) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129722695761) (lf 122608700719172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563844233) (lf 3514795) (lf 7305793459875714990136) (lf 14563844233)) (node (lf 12953493661) (lf 963856087936303132) (lf 12953493661) (lf 12953493661)) (node (lf 5973401673) (lf 7600959383852160712768) (lf 5973401673) (lf 5973401673)) (node (lf 16577880279) (lf 7305676339897124077576) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 5637693484) (lf 1044943972181082182) (lf 1564833)) (node (lf 8486466154191170060422) (lf 927853678659469352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241787937) (lf 9150548944137946316878) (lf 6241787937) (lf 6241787937)) (node (lf 14020102025499227553884) (lf 8560090967907697573900) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 155659) (lf 2105583) (lf 891789697402585100) (lf 155659)) (node (lf 12953329821) (lf 900805692213133328) (lf 134148204101712) (lf 12953329821)) (node (lf 57729796874249) (lf 1135043453861691432) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 122606687084582) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3490077) (lf 8560181044298291658772) (lf 11476787339)) (node (lf 131403384938639) (lf 900825483422728208) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960038027460) (lf 810743596075876398) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255266891) (lf 1004423674323501094) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013756563) (lf 3342661) (lf 882798992701292586) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1116978477548273692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995624981) (lf 9150566944242804670516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 122610311200848) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 3482023) (lf 1098979471933440056) (lf 10537361547)) (node (lf 1441222253865320480) (lf 131948911886376) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12765561280206010400794) (lf 7896125307828606435400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955257345633878072) (lf 828737105475076104) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630618117) (lf 1056893) (lf 9002983962463372509196) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 5637472272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 1080962874132037676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892455) (lf 1004421473286946824) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3522857) (lf 9003001981259928535060) (lf 81000834017446539126980612)) (node (lf 102816619602099) (lf 927853678659469328) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 1116988373153251374) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68726792233005) (lf 1004410480989077554) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925139) (lf 3457359) (lf 828760195219259442) (lf 12147925139)) (node (lf 11511308769138242388008) (lf 7084369465202851627036) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 102762974726248130400632852) (lf 9298059833138968330294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582258228) (lf 1099000919389798492) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10478164982626875817996) (lf 3375485) (lf 891820485607211076) (lf 10478164982626875817996)) (node (lf 97926090784102505085681668) (lf 837769590141796392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810525) (lf 9298122893429356281928) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 1098953083654373384) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 6567806583544469602324) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 136347495268368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410282221707) (lf 927847081589604396) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908841) (lf 1044957718492545036) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3162419) (lf 828753596270444582) (lf 5301985295)) (node (lf 1387172460461703188) (lf 136347495596048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7583965257) (lf 7896071253637961613364) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 1004423675531460664) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159239) (lf 3490135) (lf 7969939293626715226162) (lf 12282159239)) (node (lf 12550758555) (lf 9298059818845317169180) (lf 12550758555) (lf 12550758555)) (node (lf 119311441649815) (lf 918836584202731578) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 7231790284410349322248) (lf 8121147507) (lf 8121147507))) (node (node (lf 8117288054694580748428) (lf 85764860043292) (lf 9002956971651933814852) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 927847081589604392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 121510733389981) (lf 8855401037858544992332) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980598971) (lf 6567788564747913576460) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9740205138888510980100) (lf 3244301) (lf 828743700665794580) (lf 9740205138888510980100)) (node (lf 164933992292394) (lf 1080962874132037648) (lf 164933992292394) (lf 164933992292394)) (node (lf 51132458688525) (lf 113255335444524) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915977) (lf 122605479493652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389081661512728584) (lf 3473723) (lf 9002983976757023670310) (lf 10035389081661512728584)) (node (lf 1482901) (lf 85767544438812) (lf 1482901) (lf 1482901)) (node (lf 102158438020456222074355730) (lf 9298077846437966217268) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209296) (lf 122608834707526) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14564139169) (lf 3260771) (lf 7969876246530466807864) (lf 14564139169)) (node (lf 105565599989916) (lf 1134992876326518812) (lf 105565599989916) (lf 105565599989916)) (node (lf 8120901717) (lf 9298059838636526469184) (lf 8120901717) (lf 8120901717)) (node (lf 16577650871) (lf 6789203534629336137736) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 95663149137955) (lf 1044943972449714246) (lf 1564827)) (node (lf 48933166964805) (lf 1117004865827602472) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585337443753263136) (lf 9298239990318203011150) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 16980599005) (lf 7453313345080875483148) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1204357) (lf 2056431) (lf 909804095912099852) (lf 1204357)) (node (lf 417827) (lf 981870486713761808) (lf 9003002015344788996178) (lf 417827)) (node (lf 119310502125765) (lf 927837185984806956) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 127558314950719) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3440927) (lf 972858889278717972) (lf 13624500363)) (node (lf 16107700398) (lf 963875879145439248) (lf 16107700398) (lf 16107700398)) (node (lf 990904631520952460) (lf 7527136368864564609070) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846250187) (lf 1098983323579875366) (lf 16846250187) (lf 16846250187))) (node (node (lf 1220629) (lf 3260743) (lf 1044928579018293290) (lf 1220629)) (node (lf 1515577) (lf 783712102706954268) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 9298276004821570879540) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 134155384815696) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698111123) (lf 3277173) (lf 8117540271112959230008) (lf 14698111123)) (node (lf 2105537) (lf 95663149137960) (lf 2105537) (lf 2105537)) (node (lf 138003542139091) (lf 9298077857433082495048) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 7748515291257270468616) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1122437) (lf 8658034753) (lf 1044912086612508684) (lf 1122437)) (node (lf 100067236438150) (lf 136347495235600) (lf 100067236438150) (lf 100067236438150)) (node (lf 1663051) (lf 900819985864507436) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1099000913752653832) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3260715) (lf 6789167522324991524902) (lf 112710479093899)) (node (lf 133603213598867) (lf 1080976068271767568) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 819754093865517108) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1004423675128807474) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 3244369) (lf 8560172053591711318066) (lf 810733704834072708)) (node (lf 16711622839) (lf 9150404801462079504412) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587207) (lf 927841584434233398) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 5460866824533992112136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361557) (lf 3473789) (lf 909834884116725828) (lf 10537361557)) (node (lf 125907840344261) (lf 927841584031383592) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 9298239987019668127816) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9002776801278559600660) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 927837185984806928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 918844280247222316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454227497) (lf 1004393986301149204) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13892706439) (lf 3375413) (lf 882796791798988838) (lf 13892706439)) (node (lf 134702591025331) (lf 1135024762163740688) (lf 134702591025331) (lf 134702591025331)) (node (lf 101553901283135817486237712) (lf 7527172400960118521908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 1004411581708681284) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416376981) (lf 3391835) (lf 9002956961756329164850) (lf 12416376981)) (node (lf 138001260109979) (lf 8043699236229295472668) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076798002144061571270) (lf 981886979388637242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 8559955857719852957704) (lf 7986896951) (lf 7986896951))) (node (node (lf 221207) (lf 2953117731) (lf 9002983993249698086980) (lf 221207)) (node (lf 113812943986823) (lf 1135012667535654952) (lf 113812943986823) (lf 113812943986823)) (node (lf 121510666272924) (lf 9150666036628746534988) (lf 121510666272924) (lf 121510666272924)) (node (lf 16846250171) (lf 8560036924712169029644) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13490004103) (lf 3408145) (lf 8560117993903508357140) (lf 13490004103)) (node (lf 11142328850567594852390) (lf 900819985864507408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 117653516222508) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 860285396503117862) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812111379) (lf 3375425) (lf 7231925411090868355114) (lf 1812111379)) (node (lf 1499191) (lf 783712100156801052) (lf 1499191) (lf 1499191)) (node (lf 133605361344659) (lf 8855364995867386429492) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541480) (lf 1044957722384859206) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 972878685320429716) (lf 3211625) (lf 9002893914660080746552) (lf 972878685320429716)) (node (lf 138551351476380) (lf 9298275991627431346204) (lf 138551351476380) (lf 138551351476380)) (node (lf 136903762043081) (lf 9150503900445091135552) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295513) (lf 7748434226463977652232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1826967) (lf 927853678659469347) (lf 111057922818122) (lf 1826967)) (node (lf 57729796874311) (lf 1117005965339246632) (lf 57729796874311) (lf 57729796874311)) (node (lf 876647) (lf 1135024762163740756) (lf 876647) (lf 876647)) (node (lf 16980549853) (lf 8560117989505461846028) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1204363) (lf 2023647) (lf 945832893065330700) (lf 1204363)) (node (lf 1867908) (lf 2953117712) (lf 1044953868054364248) (lf 1867908)) (node (lf 119310502125705) (lf 837768490630152236) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 1004396184519131144) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740152582155) (lf 3162407) (lf 7969939277134040809492) (lf 24740152582155)) (node (lf 1966272) (lf 1135012667535654928) (lf 1966272) (lf 1966272)) (node (lf 12322785372643846045710) (lf 900815588623450158) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727060930667) (lf 1004411579963850794) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3162443) (lf 9003056036550084984874) (lf 46732801187861)) (node (lf 35737953558569) (lf 7379508363183486566428) (lf 35737953558569) (lf 35737953558569)) (node (lf 48933972254741) (lf 7600923349557583544374) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867109) (lf 122609640243282) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 990893080339775544) (lf 8043618171440365453450)) (node (lf 680003) (lf 864790088797028392) (lf 680003) (lf 680003)) (node (lf 138003407855819) (lf 9298086864632337252424) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238745) (lf 891787498379329544) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221601413) (lf 17249050873) (lf 6567788569145960087572) (lf 13221601413)) (node (lf 1035927981531652230) (lf 102258474057744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918146) (lf 1080963973643681836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577798375) (lf 1004400582834143244) (lf 16577798375) (lf 16577798375))) (node (node (lf 112160656171146) (lf 3457325) (lf 9002776811174164250662) (lf 112160656171146)) (node (lf 1089973376486105234) (lf 963883575726948368) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436465169) (lf 7527109350565335220276) (lf 5436465169) (lf 5436465169)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659591) (lf 3293523) (lf 8117459203021131530290) (lf 5838659591)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 1116992771199762486) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 7231754255613330292744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88521223348365) (lf 3383707) (lf 990899676335702084) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 1135007169977434152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 8043708269816829296716) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 6124985642184786214924) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7748434233061047418900) (lf 11208351879)) (node (lf 129205167055019) (lf 837768490630152208) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 1080973869248479276) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 1004410478975811604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3473719) (lf 882796793678037030) (lf 44531361898505)) (node (lf 12148170901) (lf 1135039055815114768) (lf 12148170901) (lf 12148170901)) (node (lf 47834460741651) (lf 8043681235024925491252) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129856946281) (lf 1004421477313478724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14564139159) (lf 3408225) (lf 9003001997752602951730) (lf 14564139159)) (node (lf 16980123835) (lf 927827290783072284) (lf 16980123835) (lf 16980123835)) (node (lf 9076798001593970114710) (lf 8855419042361449857082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 747672310303211528) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551816850932691550222) (lf 131948912074792) (lf 1044942872938086468) (lf 10551816850932691550222)) (node (lf 118211393151111) (lf 981894675969933352) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827035) (lf 1080977167783460942) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 6789203536828359393292) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2885787659) (lf 3522833) (lf 882786896194338836) (lf 2885787659)) (node (lf 11745452175) (lf 1116992771199516688) (lf 11745452175) (lf 11745452175)) (node (lf 59929625468997) (lf 1080981565829988396) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621465800) (lf 882810541465698342) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5570256915) (lf 3506497) (lf 7231952432688632627242) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 864776894657429532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089990970752647314) (lf 981883680853753908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 1004418179181199434) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269787) (lf 3244397) (lf 909828285167910968) (lf 1269787)) (node (lf 516143) (lf 102258474057768) (lf 516143) (lf 516143)) (node (lf 136354006221000) (lf 9150512907644345892928) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306077753) (lf 7231952413996934955016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1318945) (lf 1080977167783411747) (lf 115455969345616) (lf 1318945)) (node (lf 57729259986953) (lf 136347495596072) (lf 57729259986953) (lf 57729259986953)) (node (lf 876611) (lf 1117024657037197396) (lf 876611) (lf 876611)) (node (lf 1056879) (lf 7453367388276404027404) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 286725) (lf 14093889000144529899582) (lf 8560172032700990390284) (lf 286725)) (node (lf 270353) (lf 810733698323546128) (lf 120953527566416) (lf 270353)) (node (lf 48933166948361) (lf 1117012562409111592) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 9298276025712291807322) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3375389) (lf 882786898073387028) (lf 10403029131)) (node (lf 96218744414351) (lf 1080966172666970128) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1117024657037197356) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3227973) (lf 7305793452179133595690) (lf 14161191059)) (node (lf 135801968418983) (lf 963856087935975452) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972369429) (lf 9150548929844295155764) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644179) (lf 3408241) (lf 990893079265935416) (lf 3959644179)) (node (lf 1581121) (lf 5637505064) (lf 1581121) (lf 1581121)) (node (lf 67626206978075) (lf 9298140903429819285568) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445950812216) (lf 7969822176946659196936) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1409359877) (lf 2105473) (lf 9002956940865608237068) (lf 1409359877)) (node (lf 30239321546759) (lf 109955994943504) (lf 1098999263142969436) (lf 30239321546759)) (node (lf 128107668906121) (lf 98961684070444) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 1004413776705437704) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3375401) (lf 8560262109091584475156) (lf 42334217707533)) (node (lf 63225878437907) (lf 1080973869248479248) (lf 63225878437907) (lf 63225878437907)) (node (lf 113813078204559) (lf 963865983540953134) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 122606955888682) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83418980840616371454885892) (lf 3342667) (lf 7969822200036403380274) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 8855247889082935050268) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327135043605) (lf 900819986669961270) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 1099000919121363032) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10477894764999764770828) (lf 3187075) (lf 891820483728162884) (lf 10477894764999764770828)) (node (lf 1613893) (lf 1080962874132037672) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 1135017065582329928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 972852292208951304) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1006706695) (lf 17248952513) (lf 7969741118750436147220) (lf 1006706695)) (node (lf 1333096278779019272) (lf 5637505040) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129206509478091) (lf 1080966172666970156) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3457327) (lf 8117369124431514189862) (lf 3154255887)) (node (lf 64324987412501) (lf 117653516222480) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 7527136372163099492404) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 1004418177973239864) (lf 16175194347) (lf 16175194347))) (node (node (lf 1761431) (lf 3408215) (lf 1044932977064804402) (lf 1761431)) (node (lf 12550824107) (lf 900805693018800156) (lf 12550824107) (lf 12550824107)) (node (lf 135804250415315) (lf 7527172404258653405242) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 9002641686692668473352) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572181645) (lf 98959536447504) (lf 8117513256112264724548) (lf 121506572181645)) (node (lf 56630687948871) (lf 1116994970222805032) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389369885) (lf 1080976068271833164) (lf 8389369885) (lf 8389369885)) (node (lf 16980599027) (lf 7748299120674179547148) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3293449) (lf 7231952420594004721684) (lf 1122313)) (node (lf 128655344099466) (lf 98961684070416) (lf 128655344099466) (lf 128655344099466)) (node (lf 59928551710789) (lf 1080976068271767596) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 1004421474092253204) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 82209907356971112272592904) (lf 3359035) (lf 91266713518118) (lf 82209907356971112272592904)) (node (lf 16443187381) (lf 864776894657396764) (lf 16443187381) (lf 16443187381)) (node (lf 102158438020456222141603906) (lf 8043699249423435006004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 1098986069003108415) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14564139157) (lf 3539297) (lf 7453367412465659838520) (lf 14564139157)) (node (lf 16980123829) (lf 981870486714220572) (lf 16980123829) (lf 16980123829)) (node (lf 8120901719) (lf 900825484228100160) (lf 8120901719) (lf 8120901719)) (node (lf 16577880247) (lf 765686708812726280) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 131948911886371) (lf 108858899562566) (lf 1826977)) (node (lf 8486466157489704943750) (lf 112155823800360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585337443753328720) (lf 8855419053356566134862) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 14020102025498824900700) (lf 9002812825677532119052) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105567) (lf 7969885229540465754124) (lf 77978150488493595035746308)) (node (lf 1581217) (lf 918820090991050768) (lf 8117540285406610391122) (lf 1581217)) (node (lf 57730333745161) (lf 810743593928343596) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 122607895044152) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3522845) (lf 9002902902068126203924) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 918839882200645648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 9150395804158429397038) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7181262891) (lf 1044940128051331110) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 3162439) (lf 9002893906963499352106) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1134992876326191132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 9298140896832749518900) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 127558314950736) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 3506545) (lf 7969939296925250109496) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 136347495268392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12765696388745191374874) (lf 8043699260418551283784) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 9002839845076273135624) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 8658067521) (lf 8560280119092047478796) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 117653515862032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 1116991671687872556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 1004423672310235144) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098442) (lf 3162411) (lf 1044916484659019796) (lf 81000834017453136398098442)) (node (lf 100617462112403) (lf 112155823800336) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 1135002771931168814) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110016824881924623630630988) (lf 1004411580500721714) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537312389) (lf 3490127) (lf 9002839868166017318962) (lf 10537312389)) (node (lf 12416639157) (lf 7527091322972686172188) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726246480931749908) (lf 7600977392753112088630) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434528969722038816768052) (lf 127558314983528) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164980977407000588) (lf 3391869) (lf 9002902928456405270596) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 864791188308672552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869909) (lf 8855419050058031251528) (lf 6241869909) (lf 6241869909)) (node (lf 9187586568371679461560) (lf 9002956938666584981512) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 6789167512429386874900) (lf 4764852231)) (node (lf 1333122668064743432) (lf 138546786959376) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 129207314800843) (lf 105558753935404) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 122604942622732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3195187) (lf 7969822193439333613606) (lf 11745222795)) (node (lf 1387172460663054356) (lf 138546787287056) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 5436416017) (lf 8043645206227906461748) (lf 5436416017) (lf 5436416017)) (node (lf 16040943823) (lf 1044957721445335096) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642887) (lf 3539287) (lf 8117513246216660074546) (lf 14429642887)) (node (lf 16845856939) (lf 7600977378459460927516) (lf 16845856939) (lf 16845856939)) (node (lf 135804116164807) (lf 8855355991966666555450) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 270363) (lf 85766403620892) (lf 8117540277710028996676) (lf 270363)) (node (lf 98531217821732469624815622) (lf 105558753935400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139103053766813) (lf 9150548943038434689100) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 6789149493632830849036) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 7748461254658811691028) (lf 79791760605864921497911300)) (node (lf 1351139264859291660) (lf 1116991671687872528) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928551710733) (lf 1080977167783411756) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 1098983322371915796) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389081661512712200) (lf 3506491) (lf 1044926380263669798) (lf 10035389081661512712200)) (node (lf 2007221) (lf 1080949679992406044) (lf 2007221) (lf 2007221)) (node (lf 133605361377491) (lf 927840484922605620) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132188991568) (lf 1004418178912763974) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14564139145) (lf 3309923) (lf 8117450199120411656248) (lf 14564139145)) (node (lf 138551351525556) (lf 9298140883638609985564) (lf 138551351525556) (lf 138551351525556)) (node (lf 66526426865737) (lf 7600977398250670227520) (lf 66526426865737) (lf 66526426865737)) (node (lf 9150697582724241866934) (lf 7231925392399170682888) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826971) (lf 95663149309998) (lf 9003056051943247773766) (lf 1826971)) (node (lf 57729259987013) (lf 1135019264605519912) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585337443484827680) (lf 981902372551442516) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 141304224719069) (lf 828739302619283468) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597573) (lf 2056415) (lf 8117477196528920117260) (lf 1597573)) (node (lf 15369412741) (lf 1080949679992307728) (lf 9003056058540317540434) (lf 15369412741)) (node (lf 128106595147973) (lf 95663149137964) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 1004384089891045384) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 1044916484390387732) (lf 7453250302387237781643)) (node (lf 1966254) (lf 981890277923356688) (lf 1966254) (lf 1966254)) (node (lf 120960037978252) (lf 864786791604420654) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846250155) (lf 1099000915765919782) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465171) (lf 3293511) (lf 93465736773674) (lf 29139004465171)) (node (lf 35737953558581) (lf 9297942725255005323292) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672078421) (lf 8855274924974350483510) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159701) (lf 1004421478253002834) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550627467) (lf 3309941) (lf 8560262128882793775160) (lf 12550627467)) (node (lf 565315) (lf 1116988373152940072) (lf 565315) (lf 565315)) (node (lf 121510733439131) (lf 8043708267617806041160) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 8560172030501967134728) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221568645) (lf 1056881) (lf 9003056020057410568204) (lf 13221568645)) (node (lf 126456052433063) (lf 138546786926608) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033081294923) (lf 918834384642424876) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798631) (lf 1004384090159480844) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3309867) (lf 7231889380094826070054) (lf 112710479093893)) (node (lf 837769598330101906) (lf 1117004865827602448) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 62127843434569) (lf 9150404814656219037748) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211051) (lf 1044957721042681906) (lf 7584211051) (lf 7584211051))) (node (node (lf 1237015) (lf 3162451) (lf 882803390747803698) (lf 1237015)) (node (lf 12953526453) (lf 7527109337371195686940) (lf 12953526453) (lf 12953526453)) (node (lf 48934106587159) (lf 9150512902146787754038) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641320629) (lf 6124949611188743929864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537361549) (lf 3506557) (lf 9002920942854914785348) (lf 10537361549)) (node (lf 112713432342661) (lf 100061195714600) (lf 112713432342661) (lf 112713432342661)) (node (lf 68725718605909) (lf 9298276015816687157320) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 1044909887589253128) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 6789203541226405904404) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 95663149137936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 927851479636181036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500738601) (lf 1004396185324437524) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892968591) (lf 3424565) (lf 7748515307749944885286) (lf 13892968591)) (node (lf 1482931) (lf 1080983764853276688) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 7600959377255090946100) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563860629) (lf 3490139) (lf 8117540267814424346674) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 8855355975473992138780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191327264458147414166) (lf 1080966172667183162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 9002677715489687502856) (lf 7986798647) (lf 7986798647))) (node (node (lf 221199) (lf 4496654376) (lf 8560280149878373056580) (lf 221199)) (node (lf 127008023060679) (lf 918844280247222312) (lf 127008023060679) (lf 127008023060679)) (node (lf 138553297944732) (lf 9298276018015710412876) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846119099) (lf 747674511205515276) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13490004101) (lf 3440913) (lf 828743702544842772) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 918834384642424848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625501773) (lf 131948912214060) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117024664621465828) (lf 1004400584578973734) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3422724115) (lf 3408193) (lf 801734197529428010) (lf 3422724115)) (node (lf 31339772796967) (lf 810733698323677212) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 9150512901047276126260) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 122608834936902) (lf 1990771) (lf 1990771))) (node (node (lf 972878684649324680) (lf 3260777) (lf 891813886658396216) (lf 972878684649324680)) (node (lf 532543) (lf 95660598984744) (lf 532543) (lf 532543)) (node (lf 14564384969) (lf 9298077853035035983936) (lf 14564384969) (lf 14564384969)) (node (lf 66528440295481) (lf 8117369107938839773192) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1564815) (lf 112155823800355) (lf 9002983996548232970314) (lf 1564815)) (node (lf 44535120453641) (lf 117653516222504) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 1080983764853276756) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 828739304498331660) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1597579) (lf 2023615) (lf 990868890010124300) (lf 1597579)) (node (lf 15302295684) (lf 98959536488464) (lf 9003056061838852423768) (lf 15302295684)) (node (lf 128106595147913) (lf 864790088797028396) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1004400582565707784) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3211559) (lf 8117513229723985657876) (lf 24740957888523)) (node (lf 1466419) (lf 918844280247222288) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 9298059828740921819182) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722712109) (lf 1004418177033715754) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10182836931262867980292) (lf 3195211) (lf 1098971775352274986) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 7527082315773431414812) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327403610133) (lf 864791189650931766) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 3424633) (lf 9003002001051137835064) (lf 1286173)) (node (lf 1614019) (lf 900818886352863272) (lf 1614019) (lf 1614019)) (node (lf 120410684874907) (lf 963880277192114248) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 8560181037701221892104) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1220741) (lf 17249050865) (lf 6789149498030877360148) (lf 1220741)) (node (lf 31338833174537) (lf 105557411594256) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 1116992771199516716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257863) (lf 1004403881369075724) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3506477) (lf 6789203551122010554406) (lf 918820095354028164)) (node (lf 1089973376620322962) (lf 981897974504865808) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62127843434513) (lf 8855274923874838855732) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960527) (lf 1004410481391730744) (lf 7449960527) (lf 7449960527))) (node (node (lf 5838921751) (lf 3391829) (lf 8560181060790966075442) (lf 5838921751)) (node (lf 1116998273120780468) (lf 7527136358968959959068) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104419557713788998) (lf 1135007169977679926) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135043461982863588) (lf 7305541231908302716936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805813389) (lf 3441023) (lf 1044942872669454404) (lf 10805813389)) (node (lf 1026930679425286276) (lf 864793387331960872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389369941) (lf 8855365009061525962828) (lf 8389369941) (lf 8389369941)) (node (lf 8255332411) (lf 6567707499954620760076) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355835527) (lf 3178761) (lf 8117369114535909539860) (lf 13355835527)) (node (lf 129204361715851) (lf 864790088797028368) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140427) (lf 1117002666804314156) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 1004411578487455764) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 18143082815497) (lf 3506487) (lf 9002893904764476096550) (lf 18143082815497)) (node (lf 16443154611) (lf 1135043453861691408) (lf 16443154611) (lf 16443154611)) (node (lf 63228026200147) (lf 8855337974269622157364) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946257) (lf 1004423676336767044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805747849) (lf 3440993) (lf 1044932977333436466) (lf 10805747849)) (node (lf 12550840477) (lf 7896134290838605381660) (lf 12550840477) (lf 12550840477)) (node (lf 1777753) (lf 9150566947541339553850) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 747672312182259720) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 98959536521251) (lf 9003056050843736145988) (lf 1319067)) (node (lf 8486466157489772093634) (lf 1080973869248479272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827031) (lf 1117005965339295822) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 7231925394598193938444) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 5033271307) (lf 3178773) (lf 7748515297854340235284) (lf 5033271307)) (node (lf 16040452267) (lf 1135007169977434128) (lf 16040452267) (lf 16040452267)) (node (lf 51132458639373) (lf 1117010363385823276) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621449416) (lf 1004410480183771174) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570453523) (lf 3522881) (lf 828755795293700138) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 900805692213264412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056095482002) (lf 1080962874132299828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1004421477716131914) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946378259) (lf 3309933) (lf 7969903268128231079992) (lf 1946378259)) (node (lf 1581247) (lf 105557411594280) (lf 1581247) (lf 1581247)) (node (lf 1794139) (lf 9298086860234290741312) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 7305739390291907379208) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214830097) (lf 136347495596067) (lf 1098993765584617552) (lf 2214830097)) (node (lf 48933703852101) (lf 138546787287080) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 1135039055815114836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 882782498147827724) (lf 1007735) (lf 1007735)))))))
set_option maxRecDepth 524288 in
private def p36873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ec86747b38f9a20923d7c7b310161eba48ec029259101ee03d83972591215641f87f680f74b2403d801f1f0e18a48cd86130c0e180c1d38409123a241c484885310aa25f44ca91971266465494e845708b646148cc84970fbe1b9401d86af0bf64b6c398529d926618a48cd9197003e3e1c20483a7232a466c32691990fbe461421986e51b4e368c41f92838f961fda499c6292336465c03d801f1f0e102448e8905109e24cc481884b126e0e9c32692830afe164c94e918f20e21be427580f101fe449c95a91850866362c2399198a56b173401f82dd02694a0e03d801f1f0e181c301845708b2116c2448499233246147f880e10dca13528cbc5270a42143c8389195231e041c8cb491d8c26181c30183af0762116c290850f257e115a03dc01f1f0e18a48cd8613003a022c7f880250c5645b41cb840900f624741d89283232e465203dd199120e214c436801f1f0e022c7f8809522024ae403d92a923094abe3ef84830d654aa6012847b01c202b20ded2771205007e314919b003e1bec89381bd00260b5c10c401f803e4662941c47f08ca4b028cbc6070c0a143c95a401f837a18a48cd86130c5645b49619197123a241c429801f12fa45fc04a808b22023fc43438269255d24761cb83af005a3fc404392a8921f084c10a92d72201007e34281bd0c5645b4961839700f619343009185121e212c48e9283088210a400f490f8c5645b41cb81bd002618a48cd8903254a243a941c62923361a140de862b22da4b0c1cb807b003a006430386050c02247449b8443088215fc24c83e709fa14cc315916d072e1814765918f253e143c27480ff01f2449c9419070a5d317fc973c97b134e25a2972c27304714b8e1cd86850bfd4b8637c86fb231e044489352df8fbe149439852ad8d0a1ac2440c031017506f60de8607006a00848cc862b22da18a48cd861311023fc4240802d255a4b8496f8218a5c30e5c95283b320e2143c083918ea5bf0b04315916d233212043038035004203c48cd86130c06240c483884b10a623344be82d7224e085437d82ab0682099c88092dd8d0e09a435852ada55a4662965c20b02e922060de8607006a0084078862b22da0e5c8cc862923364b2c838802f0a4e4b640cf81cb232a11f4952890910aa220409392db8582086296cc03501714b2e0e280b8921f49b483841bd921e015c02a80111d923b2c315916d005a00bc7f89071017206cc0de81fa921f180c7648ecb259644044878ff104ce015c02a8011259e24ee1a681fa921f4b2c8808059219e18ac8b6919900b645e41f786330732011400d80110c2612041d789031096243c1e684990c26466424083af042218a48cd86070c064b642fd868522fe116448488552332184c10c82c105da24ea96cc613075e240c42589690bfe1bec96bd2bb224d4b561d786b325a7241c966c99912f94b2e02c90cf0c5645b48cc868700b645e41f782110732184c96692cb1fe2120403e83af1206241c4258853115e25f412a86b125a309cc36d8296a597015c02a80111d923b2c96552cf837e02e2966c05700aa00447648ecb04d23fc4965c0b9037e06dc0fd52c98c5645b2963c4fb231d4b163018264927724ec83852b1a56222ba961c46709024b068bf808b1fe124ee49d85250a264afe8ca8593231d24ee49d8995253a1cc43ef9194a57b1db40a8830ea577181416b834705794ae61349198a32f18948c28401232d4ade3129196a56b463c2c984fca5672474958c9a712054abe35892ad8dca461200fc01f0032126424d83e322f14aae00c801300f14aa61cb92a520e23b2476583af005a00a47f88f87010a4a9e0af815303f54a9630f802f0a4e0eca951c48b07814a8628980f9024d4a7e3b681510ab14a762bf8593231e0e7437c80f909d54a6e4c18880a5331e3c3cb8824a52f1e2c46c89bd13394a563e585a6a527189410d5291811202e2947c7930f462092945c3a325150c0e181928d80c208ea945c699012a1152944c2ef05c641e2943c2ef05ae4192081c39f08420efa080c103020207ea93ad275113912b636b84ac8963178436b84b087770e7c1dd5285828a0cbc0b848a58bc212b242ec85d1149245e4ac8916a5070b7415d5259a4b222ba940c8070dda26ec93fc9bd130949f64d3891ca4f70e7c1e052798c52087a93bc84b121d001e00380010c6a08b293ac9a712e5494e1cf9252a4e7269c45752719222247a937c14703f549b61768218a4d7215449d52698c660f32933c66724cb213c4ba5263804a00a47ff4911909e2442930c2e90431497e312821ca4bb0e7c1df525b8882216445b5259934e25ea92bc82b0dd9227e4d4889ea4ab189431591dca4a7189c1e04925820a04d242cc8591249494644f89a91161493e45e898d111549364d3889c91a32344459c9991165492e31a8666a493041c09a52478c4a18ac803524581de490e4b08879931a21e20a7c14b029e00820a4c14d02920082920c1430282008291fc7cb0322169a91ec0c701d948ee032823aa473177422284ac83b7076c0eb87bd068a1f94690c8e7137a26b23a4c37707191d0e3a486050e852eee6908325062e0c8c5dd4d21a472348418c8bd2a4730c6c1938baea46f2b342b38ac6a46b1c1c15d5233841605140bc523189a62a7a917c4c9154d48b602e806103f548ae2818515213d) (ReplayFast.packedGroup 6 0x19432583e681a7034c067802087630e5c1d84017802e181c10e51c587061d8c0a2830ea1b320ec2f550d7898e4b2284ed3830de9411e82385050a3e146c83f5047a08e144c2879080a08f427429391c489f70e9427d5041a08243642939046a083147c28d9040a08b4e8c822852721ad4e8e289850f20814e862e09366a73f051c9b6539d806a4d649cdc60104394e66320925f002208ea9cbc18303554e5628991c6a727149c28991c8a72320cc9c584d912a625544de89b112b6251c98481d10a814e3e419856d0b824dec9c6c20312ce06ac447c901111d4d9e1049366a71706243e1938989b2163a0d4c0a3253a06a21dfc037077d4e1e2ef857ca70b190433d53838d921b1c308538187060514185537f90664c243c1937d92be267e4d0899ea6f7080c2e085eaa6f3190433b537785061bc414a537588ce120480d53118c564c429b9d08923aa141c8e65215a15a476c2889214a6e3202c40987f6a6df0e5c0178125262a0ec227dc71109f54db62ef876907ae156a9b5c5df24764d643b4855aa1d7412c875851121bd4da67388f1f0a223ba227dc11109f54d9e41d85eb224e1d229b2c18509b21632951c03d25454d8e0ef81e902e122e6343807d0bfe09544b888f311710f0624283c0a6c3079c0fa8170a6bf010c1e0535d820e13f29add35526b3016411d53578bba177c27b53558c92191441242a9842a0aa29a9c20b02e1320e63f84d919054d461d2810709f522be41f88aea69f0e9427d534d8c6601343338071269725e4433c95910cd4d260a28310a4ff190411b48c1818e0dec35e883709a6465c376927f11814d1e0638278a68b1a6404a8266a68720a439087e2a6831864333533f8d0e1a3c8da46d58daa1b4430843ad872e0eb299ec21300fa095a99cca9f1686028c62a52b184d24ac280bd017267240142339030a673405c99c846520114cee204861907614ce62359017a032405c23e8ffca66f49cc4355335902620243d8533390561f8a998c1470ab14ca61c087030e0e0d5a92dc39b0d1e496c994532f88da11a48ec532d805a4c9a995c1df03d205ca994c2130106095a993c61d07654ac6240861d0d0e0e5c109807d005a095c95883b29217256448553258c564c8e021821ea64318a43a0531f92b2220a98ec6f30de2209298dc03b04314c6601d8220a62f1fd43a15315921a22164798884a627205440486250de94c46021821ca61f182430587d8a61b180c30287d8a477192c91d530b823a06aa984c56d0bd54c1e35e837d018e09da4c3c9af1362261a1c6c82d06ee08241c653058d7a1aa43755303905e0e2a980c83709a617b297fc2f325d94bf61cb84730c3a0eba954c07d25514bee37d851f01ee049415492f9919a21fa97bd023107a209297ac3a10bc2177c1f352f38f2a1e9441252f18a3e0492466c9a711994bbe17492ed807e087a0bdc17b2382187c906417b8c3618748e1417782ee07840bd52eb822213fa17ec37b05f94b9e01483af00da4b964258904871f0ddc1c752e380520eba970c213042a43da96bc065050608e2968c08b08a54b2626984bb15594b1e4de88c0a58717b40d492c192ba4afe4d88888a573083c95bc14702f125d63a98974a56b49fc49450238f921f1c30840c18d221b6205ec0bd0026030280ad0152382466c8d85015a02a11a42339022a02b47d42409014a53b075c075519b88de119c7ff51998d7a1bb28cbc6bd044a09e2256c5e101ae12b28cad195238211fc811519588fa120c7ff517fa03e481c24091bca2f308241c7916d8bda449e47e896392ca258a880c6251f0f00ec10e497d86f60c741c7c209071d25d61bd82250d7a09e40ec82fe92670514107833102f124763e181890685243e1c087d5115f1b1c412489d8e22044415d48618bfe4b9c3594853858e149c07b8126909f18e402983ce909726a4430401f803e4ada38dc039038a04d203dc04d00e1007e00f8f87123a01ec8bf839b0c521934309862b22da46642048467075e240c482884b109e22744b4897512661c6c42990cf115e25f48bc8633121e4b8a4bec6070c02019421983e4921f180c3008213042a4404893827b04c60ab411b48afa336181c30286f925c24b1a429c2110c6a090c025822d25a2199238dc01f1f0e18ac8b68409123a01ec8bf839b0c26466423383af120e214c4be8903109622bc44e86850e361abc36d890f219e084431a8243009608b48c7c273052d243e10c8011231d1c6e00f8f870c5645b4204891d00f645fc1cd86132332119c1d78905109e25d4481884b12d2193431487af233646548679197003601944879179085e18cc97187150e3633828cbc6130c52466c00f8f87123a01ec8bf91990c5645b4204839b08ce0ebc481884b12d224144278975232a433c457918ea32b084431a824325c61c54333518fa3321a1430082190472005401d827304f6243c7f8910100fe4ae412a4933803e3e1c315916d0812247403d917f0736184c8cc8467075e240c4258937115e1a14314919b0c0a18047648ecb0a6624cc8c79195057a0aec1a081510eda156c188806525764404041890f25ca09628cac2d71265463e07892e10222463c28784e89267007c7c3862b22da102448e807b22fe0e6c309919908ce0ebc481884b12d218a48cd86011d92449c95e82150df64b8c319863522f2)) (q (ReplayFast.packedGroup 6 0xd129f0d39100f14f5e68a8b2927ae4f829f2c1850f764e229f1c6bb0dd94f865948cb71a2a2ea4416820314de133c03585ed185e2584051887901dd4f7e2f693dd92c6263a9edc92910e54f661c88374a7af172468053d58c824d629e9c0ed27a321f437653cf81de4f3643c888aa7971eec2c74987930e1f929e4c9490a814f0e0f88178a76b1f94996c98312b94c9e9808ce1a48603b265bcce1264e32dc6698d15276a4cb49e153c7843200d421953c5921622629e1d32502ee10cc01f8d0d8c4a0882683c497092211142eb4cb7a64e338468a8ba9264a3434106835b0436086498d8cc10c02180c30286290022004c00a8035007e0de43de826702ee05c49b185770abe07c40a281cd1a0e4d3c680882d196e08ec2d68759208a08945378c8f040e0a3c2f586b512da256a686cce116524c949498219006a20b42e382030866157c2f5895d12c24afc45d88791a19491610384c9014e49142f6539180aa015c0fd537f90ae2262686c203041e29bc61780a3036206b4138811503ae061435686a902e203ac6868ceb1a2207c425e93bb19ed4dce269924526014d3698080c71a220a44647499181d61bac43ec87d13214d264ae88bb04e14d1e36584aea677075c0d6532f8c3e4eaa993cce11a2a0e44669833f028a0dd4993932d80ee0862993c20b264a4ed40b992ef0c4a10ca984c6cb0de94c161e8855aa607032407652fb806a0862978c82d0b8e17aa973c02f27554b8e4788966a5bf044438882bca5ab0044967c01b02694b0e3f1861b0fc90a361c2828c835307fc0d448b9842622e2957c39725a94aa63a89390a50f15b49bf526987064d2292dc3fd2699466e10a92faa32b080c961517f872e4b9a4bac32112e945e68239372938b009c97849c390664c224e0c82b260926fe30d92de937b186c957437786ee45e24ddd19522fd26c6237932e935f120499649ab80524cea457c7c9115d0f06041925a87470e8c1e049a986fa4d1a4d3c377260526861cb932693330e5c971498d84d24aa24bec39924d1259641d897c92b311848cd495780624b3a429c02f10a52406176928684ef0df413b42578426095a12cc21304b109561098254879f0e641e742ff86f60bfa117c211045d08ae108822a845b0844116427986fa09e2220c39b08810bee1bd82fa84eb0df413a42ab842a0aaa1c5c37707150e261bb8388875f0e5c1d743ab872e0eaa1d9c397076513a61ce84e8879b0e641e644e7873a139a276c39d09d92256480889491ff240447f48f1920223c2470c90111c1232e48088ca915b2404456487d920221f20eec96503b9250e4b28942911b2594446492f92ca24ba479c96512ad21ee4b2887a801f23cc007487191e621c2434c8f310d1215e4ac885690df2564437493d92b224f24c5c98d131524b64c6892c9237263448d48c7931a231a45ec98d117922ae4c688aa928326844a048d79342235a4a4c9a1129124664d08918930726c44d749559362255249fc9b1127d23a64d888e8917726c445d496d937a25b242dc9bd10b5254e4de8952928b26f44a24929937a24a2473c9bd11cd23664de88d88eb7260c3ad499593062652472c98311c924d64cc893492432664490486d933221b24a8c9a912a125a64d389689093269c4244937934e24da403c9c1100d266e4e2880692e3270c403496f937e201a4b6c9bb100d1f164d587c48eb7266c3ad45ff92da17fa4b5c96b0bfd25a64b485fe913725c42ff489992de17fa0eec89903b9225e44b81dc912b226c0ee4891912a077242dc89103b9003e42d800e90af215c007485190a2003a426c84d001d2126424800e9113080c2f6895d136222240c181ab135e1ef43f1895b137a239c1638342a783125c22b434386f20d0a1a2c379068910fe1cd843e88870e6c221443d873610f2275c39d09d548ae28e922aa1b3082486c43bf873e0efa94ac5dd25294a8e1cf92a2a6bf0e7c9af53318bbe4cc29aec3a526b94c061039300a77f20ec1c752d187464b42975c71125d54a961cb92a4923b0de448e484f8732213a9dec623020548fe2e7923ea4c300fc930428f870a0a3a1dec39f0779168e2ee85a287730e7c1dc445987461162229c3a308a511461d184508957178425544a98bc212a2257c5e1095d0c361c1830c86230e0c188431387060c4a27bc3a509ed0d5e1c0835689ff0e9427f44f9874a13e21f2c3a107c915762ef855c8ab7177c2ad45598bbe1562185c38306150c3e1c1830e87cf0e841f343e387420f8a1efc3a107bd0f861d083e088ab0e8c22a44578746115a27ec3a509f915562ef85548aaf177c2ab53bb8d9648e22d5c5dd0b55169e2ee85a68b4b17742d245a98bba16a2303c3a10c0d471619a91c4a73f15dc9cf5357874a4d5a97fc62925fd4a7e2ef929ea57b0e0c95e52538082494a97cc0f705524be409353b98b7e340296bc64b25ad4ede0c28d0ca1bf3f3c86882692169224e44981dca083410482590ed0a3a437a9dac55f1a0216fc9b353b3805e0ec29d8d31507614ebe07c936e9107256444181248e83188433b860b0e8122a64d088a8929b25944a648db9342236a10fc235046e0044300821ea75b058c0b38432a7571cbc9d4c3b11216265a875c0f726dd411682290eaa74f09f49d2c08d04c94e8e98f8996a593192432087aa851b209414681fa8c0f) (q (ReplayFast.packedGroup 6 0x171c0d6532da65a1f9a373c95f12c2267c4c5878b100a1b9aa8dc14900420abc1875519840606142da8cf799ee17aa474c20311d1545ea8b91a10efe48a2a8bc77b0f024692642d515190a16d458755158b66171c58453e38cb64f8aa89c1510ab954463dd93b4a3f31d443c351b3a02e26c48d9848123f1543e087810b03f5543635586a71915542e32e8410aa13170c2e285b116dd541ea11814505b205d2a82c5c30b8a16f45b65503866e05c2561c4c909662b0aa80c381031e07eaa45c0d50d96522aa7fcddf097a2b32a7ec4bd1af953eea7d8adb097a37aaa7dc4d309762b0aa7cc6d701ae12baa63c13f298d53de16e92ec9983082466054f591ce0d12a0cc7c3283151062e59440a9e753cc56184b5155153ce26784bd1b3553c625984c909822a82a77c7070e8926160c285b92615230e3e188c291d3060c3e185b5068a23a40d6467f92da261233ec67d0c0219faa04c1ff10f62234a0454ed814a07fc2649486a9d703240ff84bd290d53a692180eaa8f320dc1039478a9cf04fc3ac81dd11be0bf244bc89701d54f3e9e781a6a9bb53740ca82b6a9cb012c11754dd913a537415c54e38d2e099aa70c7bb0fc9537e47481aaa9bb1c3c2d354d18b7e5342a6dc49f29b324b44b054d785422472a6ac105056d534e0a8855aa9a34ccc9969300a99f051c2ad54cd8b7e52d2a65c5eb29934cb43f141db84a6076a9dac82d2769230e129930711860d12a63c75905f9531622681990b5152ee22294baa887510c49554c3912a24c2a60c19503f552fe0a2817100ce03b2a5ed3db01d952ee404880d297316a40f588a49abf1ef43dd8d5ea79b03b49e681aaa96f2ea40d648e9911a23ba461c8e9118552d635484d31a0152ce01c80b89113171c44454b1828e4c12a57c29f061d52b60f585a8830f061c1a154ab815a52a6438890ca94f095c02588b790ae22daa16c117285952964908850a947499448254a180664e44010549fa65a17aaa4ec0370775526e32383e4a7ef1f2c9fb549987aa12aaa4bd2bf035952560a28174a927180c3068744a92318a410d548f8432086c00992c4a91b25244af548b87aa12baa44c6210e89521e075887912c25132a42d243289d520e4aa895ca90313642c5547f8e9206b4a3ec88d11f951ee06480eaa8f31aec0648990a8ef10d4256547580ce10b2a39c94512b617baa38c1470ab951be4b185eca8db189433d418b83160634010546b8cba01ac374887d01dd225e43c8896930b261437554698cba01ac9e954678c4e1d12a32c3c30941516e35e80c712b62584963887913164c1ca2d80ea930321c44c054638eca2092a30c6c5093d517e3858824a8bb1b1413b545b84d21baaa2cc6fb12d1515e47e89630bdd515601680b0a8a7031c35e8990a8a3257c48c8410a89f031c075544d8b8e20b42f6519992c2262c43c895b258e031c35e91991352090c076544b83061ef41a254498c4e4972937c5df24dd511e4c188f69237246c4b05417825e505aa22c2530689510e4a48542913721c444d54418f9606449fb516d841245b2a1fccb70dd550f692185eea8774b1c439543983e205c2a1bc149062150d606684a0a867171ca1554318402171ca12542f8fae16aaa16c17f035550ae10184d301464c04927896103ae21e407554298aca0f14a13c759027e150a361c7bd03060de42e3882d0406256c4ae88e7257e260c1a28343035606b43f287e3258601f434386fb01ee0294358897b24e623344b4825505521d5c361896ca84b134c8b65423828a0c3a9f7c6bb27dd5086063941f8e922ca407542b58fa2064c15a835699d7254c4434893a57e224a5d4c88f137129be6758ba9107e29baa0ec1890f860d12a0dc1ad279a03aaa0cc1890b21505e0958020a82b078c0f88172a8271904a08c0590471503e0f88174a81b223446f540b905a170c35693b5a76a17b2a04d29d0359501e36686f4a80b190411c540396521d22a00c82f0e914cee43d888d267603929ffc1910b514ff603580eca7f7192c1f253f98f7616429fbc4450b51323e2228c8ea49f080c92753e7888a12b2680c82b1a024c024e0c7bd13821af41298985258e239c9f3827683b71ef43f281db135a4b1c13b53f5888a4fce0cd87d70b514ede1e884aa8ddf0f44257881b0ab51ba637787fd0dd14d3610185ec9a0325744b0898313163402688c8390e9134063f288010dd529be5d48ceb14de0da414986cd25261bd2675cba914de334e1b4829c965321ec47e4a6f965234045374cc190761d22647c4ad052d30be01a822094df2ca41018ba914de33ac8b68cd306ba323c6178cc11a22028c0c1924fa60233de96081ac99d72ea45948a6f269a33ac10184bd09a633dc6888c8f19a620ec3a488fd111a30bc14980a301ae06b49dd93b6991f0d741488c2f1982323c051818304a606b4927826aa69b080c26480a522da334c1ae8cc1030606b444592bf10f225749a680eaa7e34bfc0b9516d907645b43a453ef8192127a9f6c6210cf54fae4c586eca7d3060c0d64d018b82340205fc08b017d4f5e0d692c10bd94ee635d83c50941345601a8d0c975334549dc8ba8996f4f742f74ba9996e2ea466993670ad634025d4d3d7196e34545d4835b185e33043de882d14de133c03582070bda256c4ae896111ce260c43c87e501da03bc13493e783ae) (ReplayFast.packedGroup 6 0x208440786f4ac2b149c2888f312c2757f478d5611830a4652431c86d10c54fae9f5838aac1f20dc26993012c1b4f74376560b9e1e58262ef85e12c1212ec2698abcac13177c2f08de3097a2b429f5d3eb11f5581e104883b0f7616cc4d39447a88e1f8ab02c5711e4638b42068f0aac07140cafd8e46ac03041c27f55fb8bbe1774afd55ff8a4e14447288e472bfb1c149ab55fb820e13e2afcc3a525d557de171821aabeb390c3038e3aabe70bb497655f180b60f82af7c82d0fcd57b65b695eb8b662d9aac5c61d2b154fee03293faabd316fc38f89c32bcf4df43c355e590861ec23d9c83f0f65578ea518664abc3101430c87810482199aaefc053045957763d3867aab0701fc2369582abb70aac468933cabb318fc1f155d7857a57563068266aba70d1c9a255d1927a234aae7c8430f52573640d86f4ab9713a400583cea5d34ba4adf55c789ae16b4ae355c98f96168aae3c5a30b0211b46e255c58c1608eaae1c77b0cc1570634c8456ab7f11ec37286b0ab7b09ec11c55bb82da05740fd55b180fe1a14ad855b98c660ff402683ccaafb18cc1fe957ca67b1a1c134933cab6f0c0411d54e58c6a5392adac40d0dca1992ad9c89f109956c62378440ab5f051c2ab55ad89020ebaa89c76d2a2556ae1ef83e700b610caa77c2e129dd08a61738742844f0844113822926fd56a607f86ff09d5569e07b811eab4b1e843a255a391fe2692ad0c8350f0e269447f838aab3f20d41c5559d921a2214090559b8c06183439f488381ee00bc441485d90ba2432accc90b2549565e9529595921a22140925593802a007405d55918d0e1ac2ac7c0190175563630586050cf5562e1d992d30d6156262048070ab0f1df43975585870a0dfc14d49bd8d0e26f2ac1c581088556062068633009a199403784bf079955f6026957c852b0ff403d4103904620440818294aaff18cc37283f50cc955f624d83ccaaf718ac7c3557992fe21bcab15271a4e21102abbc705269d55d607c8124aae700a41d892e500dd55c648b8898aadf0914014956d921a21a4038556b8022087269ec31d1a79559e2c984f6aacb149c875556380fa02b2ab0c68712d1040eaaa8102a7471a3c22049c59cfa4e8c4e24e7d8c2e0b1c73e4915a4d6245273ec6fb1cf955561c1838524fd51f633a87a8a77b51f40d54e958a8a3a3e02d83e49d13020c34784429cfb1dec28f872e9cf3189c9514295870a0dfc14a4e7383e607940b84e398e0a1cfa70cc4210773188c1dc4425884a0ef601b83bc9a8b01049de4103aac6040a64cc6290439040eab38e791c320e04408881f070a0dfc1778e951cfa040c71c8e8f0f561df46a28c9904a639cc73ac26304c2394e3018013043938e670c82ed2ace07cc0f2955524bd040e71c8e1905da394c01582ef1d2a0b5c73a95671cf20b0474481031d1d3a2671c8e1905da394c01582ef1d2a0b5c73a95671cf20b0430b95610a4e559273ece1905de3a54ab38e79070639f4ab68e891d1e1df461f831d171d3a2673e956d1c7238641768e5300560bbc74a82d71cea559c73c82c102071894ab595610a3e149c0818e88aadb559c73c838306fe314c619832116fd39f671c8e1905da394c01582d71cea0bbc74a95671cf20b041bf8e7d2ad65584aaf8b7eaad738641778e950c3e559273ece1905de559c408881f0f5618943d68e9505da394c29381039cfa010c0815569863a2b82ab3c2e31c3155969888e7caac7208c408838506fe440414a55618df603dc441831f2ab9557e37d80f711060c84aaec12527461cbaaadc07d016155663bd8a6eaaa70ff4319804d079d0efe31383beaaa3151420d863f07c9553e37f80ff09d1551e31394d588460efa70cd4912a8e39d49928e7d1c323a54a6a8e532aa600bc293954f0df6220e154888311a5553eaa382c71ce9535674a838107060dfca6a803f2aa239d411082c50c4a39e4aa7833eaa931094aa455578df61cba14ac6f50529554e1c0838301e203dc15b8e74aa972e8c18e8ccaaa93188c1df4e19aaa607cc0f28e1925fe18a4110803502e207cc0f295489c334c9473e95532a96204440f8e952aa2394c29395572ab23a3c3d4816f0af638642048cd8aab307cc0f287a70c4a30bc0b95557aa965544aa981f31022079440f87ab0c4a0884aaac03502e1554eaa5838306fe29bc19f8e79063e0c845ce55519d2a0e0c1bf803f04421894747954f14de0cfc3be8e78aa9f204440f954daa9a1eaaaa5c8110706207c1bf95471cea552c74a82c7058a394c73c92ef067e1894aa6c1670f51552eaa38e7503e607941c1837f25fe18a47298221058600d473c833f2a931e840b95279806a49e2aa3c3810706551615c82b70c0a550e00a8220aa830e0c1c2953f80b208d2a9ec6bd0dd554ee1bc87bd12d9507e102941e954354ec26984bb154154ee55384bd1b3154e6279855ca8bf1c3ca2f55378ea60a8418d82fa8fcb1ef43f25535814a07fc0d65461819a5182a99c14702e554c60eb80eca9b7023c04284909297081c06494db0bdd24b6064894b128a24b44ad84a10ffa548aa97c04b005201c4a96d2e5075954ae0cd87d70b4d532e41694ca96532ca41c555298306549e3de8342aa4b20b42d985ec886f16c421b84b323e551ee10384bd28f5548e10384cf0bdd54863ac813f05fd547e129944aaa3b)))) (q (q (ReplayFast.packedGroup 6 0x3b862c08df89d6f177c2ee96009c6300b430c85dd0a42587448489951c6237e42d985b50e561ccc7008b6b0dee1bec37c82c106c63acc752c105057938c629086190bbe177408384ff0dee181439782c125d9374620481651c5d37367808e312bf63c640078821101e177c2ee8f2b08de3c3437a86e51ba2373426c8dc69d23059c3d54e6b8bbe178431a86331c9b3a343038ef2937f4bfc4df4e318132124a70ac5810bba17846ed8e15097a2b2270ac5dd0bbe37bc00785e11e1614d477686072c763a14714824317f12af62bd8742937f57f404c81e703de17747348e61039a39942c089bf16ce14242808e5d1cce551c70b8e6301c228524dfce611cd257f47328099102e170424995c69273499433042e18e0e041417082bc924f556ca5489a092471e0c4cf896e90c7218c037485185d6086a2fcc48925a1014e0298639079914ee2ef85dd09f24d5c00d84e38c164bd221ec5df0bba178455e84d9157d10ee9be878a81032524448400f9d4a3c0c7978685001e3b8423380811e5210f478d85810a12138c21d8f310df213ac006800508864acc4d044e388ce1a1449c926b124224242218003134110ee21d92ff1cd510ee0078ee101023ca421e8f1b0a123a9478185811e5e119c342802f01f22684481890d24fa24dc442958309d6049472686f9058210ea21ec0811e523cbc7528f03001e3b8423385df0bba0e949758eb72bf639ac017852301ee26844868885024204940d282c1058e393421dd6271e61038e301826681bb016c97a40818b5a3cbc0078ee10c3a208440785df0bba3c3c37a808101ba038c21d8f1b074a4bacafe95fb09f24d5c75b8f311cd603c400d860b058e4bd49b783eb1de910ee797800f1dc218747528f0308ce582c27184e1087638c421e890313420eac017962d1cd60594791443d9e5e003c770861d1d4a3c0c23386850736177c2f0927d0882126c77a860700b63a4497a82110c5a25a221dcf2f001e3b8430e8ea51e06119c342839b0bbe178401484031332240c93e844109363bd43038e910422012c42440e381023cbc7528f030bc210ec6ee86df2c1e2aea040c00f1dc258540408e6b25fe3cc2040c5270a1e58bc735400f9042203c37a8f0f01023c6cb05800f09b2038c25d83cb897a2b2a071c5e11bba134c55d400f81023c6c0078f311d4a3c0c410880f103a17742f080dd0a2614147358f2302ce1eac9c384151dea3c3c37a849b1bce134c55f40dd8bc217746ed8821101e3c3c37a963c810357ec7358ea51e06177c2ee84f926ae006c305860525ea3bd40409631001e3cc47978ea51e06205c40785e12b6239349518f290fee14943ef8de0810317742ef84f900364d5c30592f51dea181400a927b001e3cc4afd8e6b073e4bac75b82c701ee1bec10a8f2f0c363a9478186850736582c49188591242265444c89bf07963ca42458e4d00fe00ac428400fac26189c3898ea51e060e6cb058e151042203c2f093f11e46535471892ff1cd64d8407c8027062a1e849c383e9082a3c3c37a8ef50a7a14ec24d804d087a249c48f8869122201b41e680e301ba17e4a7d800f0f1202044cf8890887b4fc4791862729aa4bfc9b087a1270e3c3c7528f03082a3bd424d8f2f08c21a1421e95b10b02393473c8f28a7e3582c0fa81e70abe14d477a93f12c77177c2f0963aac5b58b41f68ef4ac7b12ec6fb563b80b610641f04ecf81c2126c55f49bd84d226f2752c5df0bba3a9478d85e11d9e116400e84f89d9f3a9478d860d26ad3a962ee85e11d4a3934968808b1e5e116c244848708b23ca477086030c3a14247678e6b01f200bc1d9890d110a049416093189d9f17842ee8ea51c9a4b44243808b08b212247948ee10a121834301880f102e3b3c3fb82f126313b3e7978ecf2c3e1f7c79882f10e8d587e2ee8b6d0b6a37ea767c13126313a96b1b8ea51d9e39ac79782692c763ca4b0f92ff1e621f7c2858c7aac3f3b3c735963b102e203cb0f563b9d9e39ac79796371d4a09a4343839d0bba0724b1d87db0fea3cc430d85d508b612143598ee112fe143c48589aeac7717742eb56378bba1784b14c0950d32116294dc70705793b3e79781151d9e4a6cace8ee12c523cc428996372c731214b1556379e62026440b880f03ce07bc79481cd0fee1f7c5b65629822a02640f381ef2a8e58ac71884851e520734787850d01c22842acec02b01f20e74288959d135d4a6e767802b01f204541ce960b03ea079c79181730a6a141c77a81212c424a6c20c8909135e3b82767c5dd033e06947948ecf1e62574e3fa85d69d9f0694794819f022a582c0fa81e70a2658dc7678f2302e614d477a962100b601dc20c92f51e1e3b8430084732c520b041104ecf834a3ca40cf85dd0baa0694794845b090a3b847879629254a0b24163890d1d9e3adc438816f1c622634ae98ea4ac6f1774b1ac7db0bad58ce00c80b8ac63126c787562fabf63c6ab16c5df0bc20fa420383e100b638c2b15c5dd0bc2114c22880130c0649eab14c5df0bba00bc30f92a5121a24244428995024a1cc407880f90dee13fc78d56278c524c62b12c34706dd588e2ef85dd2bf158862ef85dd0bc20f7c1f0860900321162b0fd2ff0fed587623f83b2ac371c1c3a3545d819a5172b0cc41d2be1585e101960d0bd925464a88904958f12f4563560bac16) (ReplayFast.packedGroup 6 0xb423483ef075e240c93e8e63093656c473644a385ae0bbc72c8e71042a516221ec39105390e6e01a829d06ca086207ec5dd0fea174a065c39b001e14f4410880f0bbe17742f08e6308c6126c1fa80cb1cda1bd430a86850dca56c46cc89fd1bce378c48f927d10b20ed4932897b1132377433086af0dee138438b87710fb64d5c39f90a28197398c2ef85e11b7636240658e170846399c2b08db8819717840708aac80a339840078e5f0196014472e8e6d0bc2177c3038e552c76385c0258243004a14ec732821100fe0e6c29e86150d0a03f44b995b51cc503f642484e512d1014673080cb0bc2177c72f86071caa08441cd800f0a7a1864016846901f60ebc4858e6d0d0a03f444c87db0dee4d5c73284df00a103f648392cd08d2186434286af0dca398a028c0511cc2003c234802d0c320ecc481927d00fe11044868871074e02642ee8e6309223cc42ec40fb8bbe17841f4840907c2016c70b40cb9cbe032c72e963b1c2e003c410880f0bba398c73686f501c21b9456b40cb801e03ec733807f0c3200b42348405019503ee72f807f24d6385c01280fd1cba11a4204861901970ebc481927d087a110a028c099001e177c0f381ef0bc226fc0658e691cc20734738861701f6397401685212c3a243443484a300a2397c303926b1caa385c273c04b08db102421fc24300e101467388e691cba148430b802d2c3a240c93e846d00fe02640f381ef039a157c028843f0936398a028c53d0a42185c016961d1212265448192770736382c2ef85dd0b02161473283a525d6396410a86fb09ce1dcc3bc89690d1210e44b8894d0b0614fc2a083ef00a20f322c1c5df0bc216d45af453d8bbe178431a86331caa181c72f44e78df61cac3ef8e6c894739c47348e5d0a42003c407881d0bba399c3d4877b094637e207dce71001e203c40e80fb1cce1ea43bd85171c62128e2da8b6a81f703ec732858101f910f63428e6c81fb177473180fd087a397cb1d8e17081a139a21ec5dd0bc20fd424d8d9681fb398c2ee85e1082a108c72f8ecf1c2d03ee1cf807f0736177c2ee92eb1cb24d5c27c82150c161814078801b29aa4bd470b8e5f1cc6009424d804d109a2444adc40cb937e17742f08dcd019657ec07d80fd0946160c20a8423087a3c247778e2b0936038455d85af157d10f64df8dcd019603ec07e84a30b0614f4285843c8b07203c40e8e91270d10f678a841508463be471a849b01c210f229ec9bf1b9a03ec2c080fd1e06128eafd880f103a17743d484a30a7a16042808df88a7b178c78444a38bba3c9c78b850b1dc103f66e689bf019603ecafd80fd0945139e0708aa48947177c2ee84a31e4e3c7c2808dee8947003c3bd8f170a1638520d1c1a30efa1dec76541a39e4e1e0476940fd8ee257ec00785df0bba17842be816702ca105407e8f1f1c6a3c5477c85811d9d03f62ee85e10efa3b1c7628ec10a16160424d8dda81f7003c78380fd01f61df43bd8ec302ce3bfa07ec80f103a553207dcf072bf63bf428585e129fe3bea065cdcd137e02640078817101e38b4afd8f0f072e1864016847f019603ec77e8f070a121be41d9890301fa25a43fb84951e0a1f7c4fd40fd8bbe178431a86331d06181c77540fb88fe00b40078619072e57ec2ef85e100fe068c78f80fd0a4210244d5890d10d203ec03d8eef0c0e54bc74341a388fe00b4284958325660eca07ec00f0c3257ec78f8e2b0a4249ac1d98eef120649f4220849b1e11032eafd80cb1dfa1a1478e40fb848a498476340cb8bf617d46e689bf1c5a3c3c23f802d001e186404c85df0bc214241d98903121a24dc4388e331c263c1c9518e270812032cad484e709d6003400580fb01fa128c35f853d1d06181c2c181a30bca036cab9824524c23b0a2f2d4c3093d068e23f802d0346037c055458381320384247842d153d14f62048903249a11fc016824329ca08b4431956f019a539a251c5dd0bc236f2065c40908fe00b430c85090766240c93b85df0bc2032cadc8eeb0c0e3a0c121952e81971024709855f0d7e160c3e0847f005a186428483b3121226544868871120624dc93b85fb0b661cac3b9877912da25c44ad892f0196128c2f2853d24f5032e0e980cb1e5e17ba2f2c92f03ba179424f52a382ca38b293dc5fb0bea572a797c47f005a16d4797526b8bbe1784b0c4dbd891e36f2798c19f1e5f12f40554e33937e1a147198f329e5312f40648207287a03b2719ce2d02ca26fc6e68e2d1e1e142400785810d0a17747948e3308123682794c9bf1b9a38b478785090b021774794857b1bf13ca6342800f0efa059c7684f0f801e3b5c7748f0f0efa059c75f4f238bbe178431a86331e3739fc3038ed490c7068c06f886301553c3e77495fb1db6142c2c08f03901e20747488e309c5b37344df800f101e20743d48e2d1dae3ba476e877b0a2e38c42c08eb7abf63b6a718c5dd1bf138b640e89bf101e1ea46e6800f0c3200b4781961d120649dc75b8e310efa1dec7658f0f02c638b4121804b2c0a55cc0708f0a9e1f003c7458eff02c638b4adc849b1e153a2e2ef85e11d16181c7784eb7801e3c9c7818f07103a203c3d48e310f023b4c7878eb70c0a4bba787cf270bbe177478f8def8b02159c6f74f038a4214547934ef58bbe178474b86071df138c67188f071e4e1454afd85dd1e3e)) (q (ReplayFast.packedGroup 6 0x20743d581a31abe180417693188347203c40e87ab10da138c245803b0b5a014400785df0bc2068c3718429273656aa371c5dd1b662d2c6d886e30dca58426afc165270e10b497a82ed259d2806410880f0dea122c244800f01fa57ec40e85e11dca3c8c75f8edb1dae3b64372839d0d0a4bfc3d58ee90efa1be45008deb12d212d44b9866081fb185430c86171dca3ccc24580fc98e7126c6cc4ad187f20fbc76e486d80a238dc930886c937b105492e499b8d0a25a2436ce3f1c9e003c407881d25fe1eac43686e51c89223e103937290db4bfc728800f0efa208440786f52bf6391c2ef85dd1c0a380c26c8dfc8f83084c30a956089c71afc271464f85da4c6a2c1c2bb06ad138e7348e6d09c639c43ef8817101e1fdc0288e370076003c40e85830b5e139472d87ab0efa38022c1c0511c6e00ec2728e71001e203c40e85dd1cb61eac3be8e0689cb0b8c10c44e380a238dc251c03b193103ee25e8c7280a301440078e1309c6128cb1b8e570c2a58e472e802d090203ec6e683ae8947138c2728e6700a258dc72b8e131cd2128c7388e2b137a39744bf862b29aa21bc731898d1c2d128e0078e1309c60144b1b8e5709ca399c7348821101e57f473284a31cba551c37a8e631c2e1b940708ad0894757f4732839d0c52120c34382690a7a185401680fb10da142425144e589c6384c028800f102e203c40e855f09ca39c43d4877b0b0639a43fb87df0a2e38022c1ce712c6e395c30a96391cba00b407d8dcd0a360ec2272c0512c6e138c72b800f1c26185427295fd1cca58e472e802d01f6140c6e683b089cb138c73484e309c9128e4d792af0dee240c3ed84a30e8d13962f18e6289c7003c709861500a258dc3e085832bf613946e8800f00a2384c3e0858309ca138cafd96370c9e223c2818e9e911f58dc97f8ea90c2a00b4202803f0ef64b6c9d5464f801e384c30a802d090201443e0858309c610141d78907259a2434438890324e60e5c272855f0b5a203c40e85dd042601f4134868725fe193c99e80ad255e556c35889690f520de41a08d5f030607fc36e86e30c6206ac447899a89cb138cafd86152c6e17ec37b8e1d005a120420283af120649cc27286f90dfe4bfc75e8ea9020a0b7499e83410579139630a802d09020ebc48392cd2c6e3a7c13495bf1e11138eafd963709c6387471684e51d3d38b6b1b86f925fe13947544e1dabf63b6c37c89111dd1138eafd86152c6e138c6e8ce9b1e463b6c10982690d0e0e749748ed889c71854b1b802d090213947508dd10ee238c40b28167075e387474c890d0efa09144348ea900f601c431482f30e8a3a7402284e289cb1204016861509ca3736343826900fa12040168dcc9ba318546e88e2c9c53528c9a04dd1abf63a7c1cb85dd0a1e26bc48489950e561f6c0e485d68b071f0400786152c6e37442c18ea31d360e5cafd8e9f0a1226bc48489951c661be47144e33ac6e38b697f8ea89c531f7c3954e0ba9460eba2c1c7c1001e57ec7058583001e1f04afd8e0b1c5a1854714886d0dee4bfc78f85090dfe4ac475e8341020a0b7415e4e2d801e18d431992ff1de921b6240802d072e1a1c134821312d625a4430886d1206556c2e489ae9c534bfc7964e0b8d0e084c30a8e0b072e38ac7358f190a1e1be49e289ae9c171a1c13482130c2a3b6c7918e291dbd37463e0800f0c2a58dc70595fb25fe374474d8edb1e463b7c774821304d21a1c714c39d09061f7c37c88609ba358dc7188dd11d521df49308e989ba3120401682691c5a38a46e84e3187d20fbc204962102ca3892714c68704d212040168615255e0ebc48688710b8e556a6e8cf2d1ba20bcc7144e2d84d2120401695fb1c563c646e886f90c9d382eb1b800f1c161dec7508edd1e4238ae1cb8521137a4b4c4d74e0bac6e003c7058ea11dba3c9c134802d09020bcc71483e907de58847784e298d0e1dc430a92af0c9e1f6c37b93209c17003c3c08e0b1e5a3b3431492ee9c17003cb1b92ff1c15193e34382130c2a0e5c1d78903120e25a4966864f0d61382e24186151dd23aa40168405075e09a4343890d255e21c4aad819f1c1538563938dfe9c27003c7368e130c2e38b2709c00f00a239b4afd8f1d2c6e3a9c7098e150bba178471484510d02180cb158ee5005a38ac48183b10a1e38b2715c39d042625a437f94f71d7138a67368e2b005a38a2715c45b001e01447368e131c560ebc714c7c11dc90ba616082e91c521cba715ce6d2bf63c7448489951c5612143158f2b25fe4c949778f3305823b4437c850b2b0d38ae7368e2b1dc938b697f8f329c5757ec78e8e1325fe3ccc37c850f1c4e0b0417493ab1c531df47684e27807e086270ac5df0bc218d431989be9c270fa4b108ef707ea3c4a07dc0fb07de397a705c5dd2a292b462ef85dd15a137be24d80529b9b17746e64939927224126f3c1ff2799378e20489989b9b24344838871259a02c43598dbd833e58d25afc19f0bad2b5e31a804b048608b2568cacb15ae136456849fb8c3213924dfcef70c0e3a4a48fc1310bad24460e485dd2ba5218e204956e8f830bb431592ec80a3014435fc03f24d91a2698884908b074bfc774458185ee39fa272c3af09c310241f7840508023bb4714926b1e15137e104883b0716449c86c40cba9520eba028c00f1cc201440658e5d0c32) (q (ReplayFast.packedGroup 6 0x5d265ac56717ed27feafe8eda937f19344dec21f034525de160821a90a318a4177821a8e5725144ce462f906654621e5c3cb1bb917c6aa58cb48a7b0d1c1b944398bbe17749ab84f90c0a005492e42eba6220bac10f81150bbe177421c85f10a4e4da429e8e968be3177c2ee8e7f1db614f627c9357002a006c30586050be2088221cc1f50bbe20742ee84391cfe3b6c1d292eb09f24d5c187801b2b8910e608a81f50bbe20742ee852726d23a5c1d292eb26ae4d84187860b26b10bee314885085d74c4428885131dd2087e3148e3110a237a2090c62905d6569203dc02700f5011e0238615137d011e32681a31c0a011c090821f0a7a395210fc1a31d0204549b0932505d63bd42898e1326ae182c3174121a62219340d181151c0a07d40f38e5502e60e5c7028ddb13562414932890d110a10240238e810c9a068c70e8027022a4d849b7812105820bec77a82c71ba24c6c18089bf1abe087c0d28ef304f6373474e42fb8c9a068c314872b044200ec6af81a5262e3bca023c64d034604547028ddb0a76384c1ce80471dea18a417d89770022010c97a8e550c1626ac482926508721cac3a282eb26c125de32681a3008e3bd43148e05022a4d8417582208e5738146ed840901021dc43d09341048a36c221cc11503ea079c0b942fb8a76384c17d85111d1625dc72a40478a76384c32681a30a260e8470b853b1c2617842ef86071c0a376c02382451b6210e497a86012bed10e61ce8e051bb602042ee85e1002200644df84390c0618ac22c8e551d0626ac342890312d208546e882d3043110e61718220808f0e8470b864d034638747028ddb004e380c2ef839d08721dc43bd87731d1615f41f484151caa26ac481890d126e221443484e909d604840c2804688730e8470b87130bc2177c3038e051bb60204407881d0c9a10e43d587a90e56199c4bc890b135639543158977808626f2395ce051bb6102472a833b264910e67028ddb010210e433383e9081e4e1c74544398bc2377c2ee8df913fe38146ed808112e625e44bb89691216265421c89ab0e563a0c72a85b32c723a324dfc5df0bc226fa72ac5df0bc23c6a70ec0f901ee387470987111ba138ce1f4857c85f7147c28382fa9c630bbc93c4e258dca3bda70ec5df0bba03c407c84ff1c25386e2f094fe9c2f177c2ee86f90df6384c9758dd09c0b38143008e07806a0872702c64d01ba381c6e896231c0a384c6d881a31c363bd4164877d1c2e4c4476a4e178df203e430c802f0a225572706c5130e5d381e06e8e8100b207d440e829f1c0e0c3c11d4e0781ba3a049ac8e071c223bd4163829f1c19384617592789c1b05bc19791c51d1649e4537877b1de90b560188078810318b431a86330102376c06e82d51c0d381606e8e5485ab18d431980811bb60b54160862d185e49e43028ef505920b1c6d88dd11d0225be18082bb003656da040c64d034618cc31a80811dea25bc16a82c10c5a0b1c6e88e0500220862702d2f52b6e3a026e8c5df0bc2385a040c2d500930b04a48404780e601c40ff8049008e02042a1496f8c9a068c0338de88ef30b04992462fa64a177c2ee84f9003617c6197823a85ab381431986351c0e0b5429ec5270a220bee7188ef485ab381c31986350be2177c2f084e105aa181c8758e772c464ebc70942d59c0e00bc2f8853d0c6618d417d8ef509c20ec448188cd0bee18b4740862f21d63abc38382d50576006c11d462f85ea0c0475780f705510bee31986351ba23a2c29e82fb081205bc6ed42fb9c0e00bc31986351ba23a2c29e86310c5e17c42fb862d27560ec43bc8653121a21a417d8e8125ea49ac02280711bb50bee01783b11212265439883151c06177c2f086071c1a25bc46d90eb1d5e0bec1698301173538362ee87bb05c62e92701c5df0bc238443038e0c9ba318cc31a864d1c3a389477a8dd11e4638cc0d14dd18c9a068c31986351c4a3bd42af8dd10a7a18b408a81f503ce05cc197963b1c05395674080592b6d38ce3bd85f10bee10149734e258c6618d47128e31abfa384a712ce311c4a189c9914e3185d614f2712cf23080a38742f8864d1c4938b648392cd0d5d38969d781a29c3b18cc31a8e251dea57f470e8e130a063c8a712c64d0a3e068a70ec6330c6a1934afe8e130a0e14040288e6b1cf2357a29ec64d0a7a068a70bceaf0c0e39da29ec1f503ce14f408a81749c27177c2f08e870c0e3bba703c64d034514f632681a30a7a37a608a93608a7b37a4b11863324d63bbc0b2853d1c26381c07c86351b62049498f89971c2e3bd470dc62905be30ba70bc5f10bee561a709c6330c6a14442898f232a8e3bd2703c64d034600bc702d3111e4537a66f481f5103a0c3c31986350c5a4d849358e03a6b23a026f4c64d01fb045407e4ddb8bbe178471286071c35374638986330c6a203c40e864d0f5255647454db18bbe178476086071cf5357e2ef85e12be92d2e926885e94030224132486d9bb616fc6f446e38bba1784045845889c700f492e41a390da128c43681a305d300ec27241a3801e03f47388821101e20742f08e5b0f561df437a94fb1cc503f6271886d038e17742ea800f09c621b407e92612bf600ec22d8a0109c24bfc0d18f1d1e66143c37c83ab1212265417482188347003c43684e324c228042708821101e1bd424581c70076) (ReplayFast.packedGroup 6 0x5852b3bc32f2ced5a1e10384bd0bdd5a1619284de8db3182c30686d8ab970c3c186814d04712246ae58890975317245d4565d9052080cb2e568383064c2a3c4d37d0f1159762e387212cba17aab40c63b0ced537ea94818329bd3a063698e80acff20a438f8786acfb1cd43fb567b8cb259e21d2c3a507421552b3cc31f015d59de1589422aceb15c42b28c7ea88712e40649442ace7196432f8b8c8f1b053c2ad47898f1a1fec3c45665905a5992b38c1470af2156ab37c191039959b638f87e2acd703640fd56698406282aaf3c8330e4e16f4af356678b9616a2296c729023a14b20e8c753015e0a84a54899d03a2236477556658b86179ab31c7270e422ffab30c2252089597e52284b5148159764af895d133e260c3c387ff268558c6b1885e891d3094c474565b89ae16aab0cc55b2c321552b2cd34f0b55595e6db8da70e4e338ab2acdd70e4e33b28f1d20123760fbc8f15443827e510a5d4c7e3175206aab29c72914dd527ea4f87e4a8870f143ac9442aca346248bb83ef22d13a4e74991df07ea46baaf3d5e70bcd593e32f8412ac9b18ac31491e0ac9706442e685a8ac93173c9ff4a5589662952650c4bd09923282b23c8330bdd59160528afe898b12e42628c62ac870ab495e5641a22a1024884563f82a20c4a795c4c91e5558f6a4f95eeac7704fc2a0532d8b8e4cb47ce4339901a206c19c87aaa71b4e342f6563589a658d2b1cc3330f5558d625d8a44ac674b042f55631a582384ab17d0210efa4092b16cf41204210247ff562786ba0d9c15e5515aa2a5532b10c82d0b7e17aaa21d443094158762e384deac33052c27e56159d26470a426c0a90b8a584a425c84b1099584e10193e8ac2316a42d18195269d37ae6f584b31ba9582e3a88542ac0b20dc2f756018c0e10b2afac8db05fd57a60ec84a098771d4c61d55e18fba25b2aefc151062147b67db91dd07e247b2aa6c6392bbd4a5e94b9520a9c30434aa641cf830a52dca7041b1823a06be0d781cf0361572e46d8eeaab8f171c7ce92c10361222641688889d3b4b9403286d71d39571667a84bd14d956fe2d68496ab7b149c17b86fb110556e651984bb145554e60439538ab6f015c2ae55b585c64beaad4cdc70d52372aad2c8332951561e2e587f6a6ff03dc9bf558383360d5a972c065047101ce9728072a4eb18d456b92750cc92b0656084b3156955fe1c595a30f1555be39095e70bdd38563908e14aac31d4c77a4fa39f463ee41f78f9aaabf066c0c88372aab3018c2a683e4aa9b0d2415e554b8cca49d41175541802258caa9cc1b7017154762338998aa2b228c48b884ea8af0824a2b491b923617ba1e7c90324ee0f3aa88c34d04cd541e18f8b7eaa0730c43538c22a9ef0f142a154e7841215c4a2b54e5839602f2a6ac3fd081246b2a2bc83b28ae4efaa69c77d2441530e6138c7b0e4231e2a60c01d017152a62b880b3887617ba057c7530f15000e0598003015d51660149458a9474f14952547f883e016caec5479897a31baa2cc06f25ca2662a26d37d0bdd50f64858de285130a2436c5425811202eaa10c7290e4e322aa00d1e123f611a481c4b4b805210240258ad7169601ba9fbc27315ad25e631a84010cca25cc4bc924d1216001c1d753f188024bf29f2c6fb01ee0aaa9e6d5e3075d4ee607b8dd0a7570b24aaf48b984d222e2957c61d255d183e3b2860ea6e7185cac34e178b5e385a9b2c6152b693bd64148ef4a6bf1854adf535b8b665442496c4b91259252e25e894aa6b312fca3c53238406547297ac32f2a0d4bae1029420a553159c95452e9aa824d6a8cdc2c72335365e30e8d969d0f04347434e79840e39e270ec5b51c39373630c8dcc8f670e043d952e78c6a578296dc6152afd4b3e1079502a54712dc9dc527b840e509293cc5b927c948fe2dc9364a32f0df48cb425584d209528f4c24329c943ae3b295389f3f0804a004f9d840651327cbc5cb27ed26be1cb89ae93570e5c4d54f91806a497a798c5dd247d3cbe1b78375031e0d5a6f1c6191bc53cae25e8be484ab01f434382549e4f00fc0e48f2385da04d2307c60f029e00841ec855a9e43040409a4f1b889203442554f0f8eda534a781c63b0c7a209277ec6412b79109631184249deb15b4af44eeb8ea60bf2770c5ed29b212826cbc46707552afe55f8aa5097a365a550ce9f15412afe26784b5157d3b3e03183e09d5307a40f081cc9d4f1a4422c4e9f899e133425a8ac09d3b190c1f14e9780be07ea748c4c1099e12d45564e8b899e13342608ab4893b032425e849c87ef3a5c7458e9107fa0fda745ce971d163e4c1fa8f969d2f3a747488e9707ed3a767458f909d2f3a4420691a687ef0fdc8df4e9188063a42749ce9307de0fac9054e93a3de10048f44e9188120fc48f243f7881a0fdc8d54e8b9d163ea41f78f9c9d1710041f58f9e9d0f07bc0f68e83a8be0af2702c5671c093a0636786109cf3031c26994e9260139de101883b28fd0dde41d83769cdb1aa441586ea9cd7032425f86bb0941399e049859b08ad398604482669cbf20f43d44e598bba530272bc6bb2c1d395619d817493ff141c28f851d13fe3ba270ec1851c25385e2b0938b290617a2709c2030359381641991f89c0718ac9af4de99e0e58dc7544ddb884610e26e8c6fb055137361f793b29b6314d4aa74d5f8662))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd29fec20509724ff2a64c82d0b7e1ca43de94c90bcd3b2e2ef85dd0bc233c467984d919dd3b267658ec903f55d66362822513515d5e95f88f707115d563af875d0c215d4e1e18542aea31aec25f86ea96530814594574f866a49a2ba6c3d1260a07c4257574b8cea5792594cb2901d90a8e15182fcac33035c36b97310959397e336974a8f8f1f2c3e388130aea397c39c961907ae408aba0c8372e815d2e3399022ae9320f43fb574787a253e2ba2c83109a65d044af8961133e262c3c19743900a1bb2ba0c20709a617bab9fc7351cbd5cf63b0855a89eb13d42d549278902249ab9dc6bd018e367ab9cc62324b95cd632388248f93180c30687c8acc7598cb9a5737a6560732a01c62b24b915a62b49402a42f14242909216ad6704bc095838501a607ec0c694168f931f24b59573594de2ff43948c0cae6719645d35731a68a0a3ab97c05f07c15cb61028748adb320c4b6c54038d7620c432c86ed1312263c4a49402abd305140b8508ba116425aa01c92f2bd10396102940301c95c46b8891dea9ef1d442b494f6ae57500c077572980f2015402d84aea8871aeca2156df87ca017c45256db80b601e20e7c1ff0146073ab3bc81510121bd2b28c66b0ce2408ab24c64d0de904a641884cd2db5048e33786692045001609480050245585e41b9616a11741f41f7908aabbf197437455b7aca25b7c8b883eb22f54aa62d792a885131a4c144532185be4c82a34c7672ced4b963e59648a36b1db4aef50eb8c964b926d5c14b21d5367e26894689a67016cadb4d1b9b3e46d42b08daa97672ecc6998d1b1ae934ce18e83291a65346e1908d1aadd35ba4b02570bae1634ae69583210652346280ac5ad09bd3a763228e9c9a5734ac18e8d6a92b34054231c95908c53fde7fb972908e611ec7f457299fde12048b4572784d243fa7fbd18b22e611d47fb5725906617aab91c6af25a60eaab90c46122cd5c7e23f84711fdd46d62b68d9f9b4a159c6cf50199872089460b40bf891202fa231d01908c611d48da5019a012117480c43f9ae3e469c1fc91beae3f10141f691e4ae3b05640fd571b87da10141ff91e4ae330f447875717a2f2411c28e850321455c5602c96fcae27024c2cf819ca003144c8005711a42e144485853a98c3e00bc29393a90e650eee02183baae1f0c7c5db570d8c8a08da9efc83727be1baab85cbc917c20c7c5d842898c8a0a2231dc63b2e13189433c4c4986ee31227accf6904823d627a2cf4504823cda7dbcb7f171e0c7c5bd4bb397da2f2c18f8bb29ebf5c247db82411ebd5c26122823f21dd3ff6312968092b3256423d84731ff94cde4c6933704a95c1e79d84091fd15c16a2b8b7e9e7f3cfc1f78f44a3df10241f891eeae07137c62753a381064e8a9d7c61f275d41be83390790a1e41bab80c329064230cab7fc0f90a224dbab7ec64504712d2e1218b4a9f2b3e54293851123253e568ba851322d53d4e7ca8f4d1ea6143c7ab4f959f2a149c2888fae9f2b3e6c2898f94ad5311ccb5456fb8df21cc2b7cc5c52c63080cb1856f7a8e215f2b7ac33b0f595bce9b38b7eade35bc4122823f21c95bc68c4824321995bbe8c490cd04863e0ab30d1691f0610248c44c9b9a46362cb308c9aadab42142018f54ac8359047b18f6908023d9ab20d641081a5b52252c4a501815bb6920817880e726640148072add700bc293932ead871c44b6156e9906e5832b5ac2032d695186a6c9460adcf15dc95b56e58b6a3712b71c56d16a15b860b88177028e15f2b6fd65108020fd48b248c791da231ca2e56ddaa1e13e2b6dd6050cb25832b6cc6590dd9427e84f850f21055b5e41c838aa7bb4f74374501187e24042b6ac403221550fe41b943eada7082441d85ef224e3302b68c3c309ae14fe3a8853ead9f1eec0c285bb0b1d4b8e7ce92e328955b3639494caaadf20ccab7565b82fa596aa26c5c30bd946ce4198567289a3812775ceeb03aa0d0a6b2c2071ac9405e38f856d0b7e532a4d8d017236626c4241847f23694f5e53284b514c1359605285c527ad226e25e8d648e9f4b7ca89474d8e9a1d3c44d55a38d4e1f929b6d36d0c2147e6ad191f8ad9746243bd918cad934614901877d24015b1e10485eead8b260c3f04a99ad8a2a62059c8330ea2159c05954b18aee52c2b62c4c7151d5b0e08884fcad8353c47488a9ead7f04c49a947dd92da1f743c156bd8ea60c7cb574d7389a613246b956bb905a3b82b5cc7210e4e2b3aa54c2071066133ca5456b7896a2b12b5ac1832c61527e2e3949e923746847fa848122e1104648d8410ad671d143fb56b18c860f9a21dc43b0bd55abe41a957e9b4316d42e08da0ad5b007415e478d8c860f7a1d2c3a50f195aae1928d2aad531874a2c568f8d221152990c70726413cae043808503f528ae79596a9145524ee41188212d1e4e9449d56a9896628a2b53c4b514555a9602f83e2abd31d441e295e90a855a8e3498264ad430a84a63569f8b8a2f9ab4ec42d086615dc1f3569b812207eab4cc577299d4f264af84d72791571e10195c6ad2f0b5c1ab55e78ada579ab4ac5672c395a4e2b8965c99cf170c2d98ce6ac67171cb199322ad23081cab0568f8d26098ab46c6a90d5633b2b45c03b252146562e2919488771d4421d5689ab5610a2a1ac4b5078a17bca6c9434ac2b133cb2f4e939d26) (ReplayFast.packedGroup 6 0x1324536521da9a64872b2ac8452ca95f9e10596b302e95f961c280cf012607eabf1c56d0ac2300a910d0890a2e420a854d2212152146c85952218a3a149c91057e188ea00b41d757df88f63f42786cf0d206a3c34bef9020a95726bc01694aaafbf3c342399006afbb0f9c3048458afb71d842ac44f3a10a147c8ef43d7805e0eba1d0c3a107ae052c2794a5599422952155c6fb055525e630c897889e715642798610afb300b4bebc6190c6a4f32510ca25063e2882bead2bd0c0d5ac636596b0a9b3051c3b085790ab14a8e064856525465364ba057d3840616d42f657d18c825f22be7c6ab098e17149ef57cd8ba2125abe5c3211961514626694512c09542e266960512be2464266950aac8f081cb2357c9828a4a329d8d3b1000958fe3b6963e9c5310247148de2af8f164cb6157c5841e57a20e8c65903a15e068d297811ff15e0e3ea8356ae9f012cba74e8d9d1a181a977c62525dd5d3e11f8070ae57120423d978322655916b228a40acc71a542cc84568d33025434c8264aabb5d8c27e546b8582598aa31c7632e9d512e2e08376a6470814051972a8fcf1c843f352c389a251aa3a7c74f2579403e301860d0e8d400e01795949173403c1f590028eaf177ca3142bfa8be0afa3aac8e70b8e1ef40c1944b2a761f9496193230eaa1d5c45c536d8df203e4aae41d3850208e2077c03326d903a607481d301dd07462b88837099a0742be1c5eb0a6224fe49f895ca97b081406494bd1cd516462f694830b215f063ff8342af7f4c4421657bd888a172c36594b89acb13246b255a39056568aab9c619081255cabd1c6010c161d1a9eec4d327ba4c02bc0c269220951be41b946ead370984046969aaeeb0ca49df575f91562372b2ac3330ec61ec2b06c6bd2b6720dcba084d32c19516e41b974109a6516aacbc59509ed41be7ca906e9937326c5eb550daebe594cb2a549dad86544aa2cc4232939093632d824ca6e711e423b90089e5b03fcbba4f0d9e1a11d424092089e1b477423d91be9e03206cb8a83109de71c7c912497d88e625f276fc61d0c32187c9144ecd8d561ab46ff4eb5aa1a321c3568e089d47182430186769d1b4a7c91d4e699e1e43ac8da4e4d8ec60c3a725c6230c7e105c33d422dab6608b2717c38506fe0a4a4e5c6350cc925f61d389bb08ea11c481846b38f3a4fb2179c73b2f4506f634386b2815b2d442e38dca813f393400781a3013e38bc01a92fb05824c4410e8edf0c523a8c01789fb05e63cb448497bd132a4dccada8ecc813f02b49888edf013e39340d1802712fa003c7798f0d04863e1c0238603037a1b8c78040ad9c9a003c9888edf1d46378c48688690346009c4be8ef300e1027e9888f0d1c9603840f3806703de393407e81cd0346009c4be8eb5001e3bcc2ef85e11dbe0e5c75186191bc65164481890d048621c474680ad0c0e10b44e58a0d013e2122726c6252f023b7c75191011c9600b492f821b007e39347344ea39e1a11d47518e4aa80700fc92f4ef387d23bcc0218ede9e33084c03e88489c9b0bcc1608eb505de565c79642f39c9a3cb417995fd1cd2144478c40438086500a751c5dd0bc2116c22e92d11e0102b6056956300fe3a8cb1b8f009c9b149c28797bf1cd125f62ef85e10096013472641bd88ba126c4fd81bd12f93bce2f08f0d09c20fac201800f1de651fc71757bfabf63c6275ac0f901ee3ad2bdec6fb0df23ad675a96231e3158f6416963c89d71be4275505daf7a4194287905caf7b149c28891549dd7065408948d586360a843de87211dd623541654eeb91b2239c77557bba1d6035c32551278b8e080ca654cebae82449cb6b49558b6e4e2a3fdc5b9130a33ac9c5458f8ff61fe426c85410b1e251e4aa8946af730bc4173817499ef080c67b57b78c7e0f7abdac57726615e9e0cc97a6af0b00c4bc257b3828e082c0b957b184160732a5bd4b70fc55e76bce84ae937326e447f8748807b00f41e9925caf5f18fc74753058ec215d498257ad8c421bd2bd5c6210e7d5d36406880b2e995ea61e894b1103612a2bd3c19500415e9619d8176af4720f4b7a57a18aae15540f8881b095d5e7e1e986d3095d5e760f8855ca95b12a42558815295950be0cd942eaf371f3c3e98610af331b2c45257978c7a1d94308579584f643aabc9c03b01713a5620e8e94af230b249b9578f90861bd2bc6c8430ec21ea2bc5c6cb2e515e2625396a4af0f022c05d578581160082bc1c45b1c055e06021925eaeff021404588a4aefb1064a01536d820e00821cfc39f076a4db2bbdd2772aa55de60149777aada0ebabbac6ff0551110e342844290c7012c43157738af25cf2bb8c8370bd9224607a80f301ee2242b60c03529e3016403c4d89ad8253c425e8d88aedf08940578249115a2692bb6c7350e723a02bb5c3830ec62092ae0c0952b81192e032864aaed319bc3348610a45b1d843d55107a45a08f27b1d10722160ff47b15645814e5912325c64b07c55d9e3b4855aa9c70d3ca7157658c12180c33d5657a8be0ae26d2d6572ca633643908da4aca71c7cb2957638e1a1c2441257618eca2094386855caebf372c67287211b915d7617192929a43190411d49359a421f8a381c935120d1c063818701104947e6102883523f20e2aae8c1ff014606b26e8c6290e8d13a637d80ff1ba25744274575b8cea)) (q (ReplayFast.packedGroup 6 0x1e0c37085e68e7b02440b4971c8e6f1cf439b8610b13f0dfc4239762b13b0b249b6589b89125392c4cc89d285d625e13b88012889521e0519486b12b0f941fb58938992170c8b655878f96561ac48c7610f5946ce26991b283a30c6c0e85083a14a48ac841588f906e1bb2ae8c0c7264d39e62e28e78aa3f4afcae848c784a6231ca8f588d81465172c45c8f502e5622631087469d2f336c2b08cd88b77018c74b41cf8b76073a9a6c837269950260529408b10f15ecba558858316073217ec1d703b20bf2c41c0d5004152561979494b103081c80b4ba98f7a2ea2bf3d0eb095a192abe7c18504061642993c4d3040e4c9a092c00100160492ab8d571079925fe49e897eab331d3c32591b4932f080cbe744c38c3e1cbcb75899709865662bd3c81b101a1eaab9ac02700e1190e3219734928f251cc224017802e5f9a39ac0170e6903be00b80eeaf0b005cbc2579b802e5e6abcbc0172f2d5db600b97a68317005c0c54e5f802e397a3e3c0170f8d048e00b8122aeab005cbaa56b3802e5acaa1bc017286d5da600b976caca3005cb2856ed802e5da2a8dc0172dd93a0600b8e80a943005ca8d5417802e505a36ac0170da94e0e00b94a0a5ef005c9c15241802e4bda811c0172045052600b814891eb005c920414f802e053a010c0170041184600b861085fb23e447a88db11ce0bf2c3fc7610e0615e417887acb0fb106c33c587988025f82c24c6cb2eb5610639485bf0fc539de2da8e76b06761e424858318cea1d842ba95e4af8b07b4c19549f8406527ab19c2032c655b1e101984891db0ca447654bd8c3a60c2748c7533081362625f94bc99d7082467542a39d22362209cc13905454ff606493fc927709fc49d559790765b1a386c70d2b2d599e3e5966689eb0cc4be24195832a13d2b9fc75d2e7d034e00b80d2a71b080c9c6549f905a527a49dc693127559ee41a967aac2b0fa4b0a54358aca50d2996c82d265961ee1008984acf320d4b3c5879892e173422c584d8c3a1aba461c1891185514e264984c8997132c05386ab13214e8e41b9452924324849d15877828a0c4ac3ac02d2ab52ea60c18ba8b0e7196c3765773828e5dca9e8c8370d764f44a3d58718ada5882c37c64d30d561b6417972cb0d720fc37a575b90865d6ac34c0c916514fae32e93eaadaf0814b6b586788421242c32c06b1f51251e4a3938a92ab1d644aa57c1899e539a17ed7c105f94ae62bc92b8b03f20acc0f5863888a52e2b8bc83516514ae63b094cf028e083c19e92b902ea00ccb6d48ed8cb65c5a45ec01702464c72057c833015d09be0c487c3068a09bc45e88ec9bd7370425d8deab01f15149fd5717841212ec35d93eaa13b005c4218675213932d62b68cb4a88f4fec908d80f24d146462918511232145e626984c71485411e82391792e2e48421c7c82f288e0e3ac30c83b1651617e1219044b0bb005c3e887d52ed1616e06b8292b0b3035cc2bc33d0525615600b81f101a203540bc80ef02e95d36ba69308a7d720e49f558538c3e0ec2a29c20709a6514ac28c3fd22c9613e19e829cb09b16f41bb547d908651f2c25cf7f07de3e2a8bdc3f1081245eac22c759308961262e09682a223102488854a3908a210c14c5401905a17aa449c0c7112657429e5c4d9236f15040ea93ca8e3b1c7438a94a288df50049ba91b708de402ac23c7bd0412405a4aad845128e2552425c84b00e1610e7ff98432039521626482072c8e029ca4248d191a20aa2c22c4d92c751bae26986eab087143c81258418cbe0c84a54581b8976606aa2dc20728b550d63629434b07f0ca4b0e56c5ad8a25728e3c507238d1406280907ea8df51bc4c751ab83d205d24a8c9510759102e20591aab07b20e4376583b906e12ec35d897112c65f4a9ded3bd2e5939e60528e78b0731d8c3d65837905e0e3ac1ac7bb105e1f8ac19c1ef104960c61f5849b2fc24accad85429a8525d028f5d1e307d610048f540ff81fe0eb4481927d126e212422083c92a9d58ce4169632b05f1a1423386b0aa3b1874a8e582d8c3a09a435892d3133160ae40988090f5960a61c3829ca42342ac2889210b04f0fc480657178abe5c5ac12c0c73047081c07554e9840e53a42f65821840e134c9ef54838b8e080c416856124f2520c2f553d39062032425f86bb0cb64f4ac0fc6a90fc947ce23391f2b03b028ca75581b8d7650faa14c96110f251ea5d4c11d0e522ea2094c57102511376424813b09ba1502496c1470aee155a1e2c3c52852159449658198d9612a2a2ed47b28765172258c0d709614a6e94d92df021a4a52c0bc763061a4b24ae558158e1a13dabc6c6750aea5e32c09c335292960461059500acdf082cb374e5583124fe2381c1470af239522cec8250b3a557226ac70309a9557e39e87ae86a3557c1a8930eb01f191c3b68e8eb01b060c2e280a919ed602e95381ccb0130cc48da58078b8233da84ad1bb2406149c84a5805840616d49c65803a13614448ff560b826e582a208c5710cbe1042c00c5b10b8a16f45b357ff8b8e080c9da57fd81261162bfdc6470ec23a3abfcc5c30b7a2ffabfbc5bf17dd5fd6b0e8a02acd73cacb3557f3907a1ec2bf8c5930bad51e6a3c8a4aafdf12f45f9411182224a7a8bec46722f95fb696f8197254d5fae38284fcafd3206c40687b08e6b1cd439c8610a9a7) (q (ReplayFast.packedGroup 6 0x27e64de89f78442109c3ce938693eb57ac11044e189c2003a4dfc0e108ea45fa4cdce63126f03fcb7f8f092bfa588c78a88631d6117e609a809f0bba17842fc4915830a6012488c6050ced14164ff85051dd239c428195fb1e3d14164ff851b0a0a3adc72e48638c3e400a3d0c0ff1cc63c5478493af1db11dce30f936e8d5f12f45e6458985ae4a4a110c22103ea079c97681708a7b5d744de450785c64f62110d75d044113fe26f8cca89d71be43e043fb872e0e6476a40ff81fe0fecbae800e87f7193407f82219042203c37a843c83df0fa42028ad081ff3af443185dd0bbe03fc75595f91d8e07bc76987791d7e143c76883fb001e020437c839d05824c6471f89af12061f0474c83470442004c00a95d687f707bc40e880f0f56218c76980ff1d560fec76887db0c06003c30b80810bba177cafc8ec70df20e740d1862b0a263afc27f84eb08b64a9448187c11d320d1c95d801d04cd13ae28980f90c2e020437c839d1c1e17742f084511d861a1423392a51206241c49b8969259a13ac4fa89d113f21abc2c48773307513fe09a809f1da217742f081cb0ba238fc2288481135e3b0c4fb899b12050fee00788630bba177c07f8eab2bf23b1c09a809f034618ac7688ebf07f6067c0e5959d1c7d0fee04088630bba177c07f8eab2bf23b1c0f78ed30df20e741608135013e176422d92a512061f0429e8e9883df26f40f781f503ce1e820f7c1351222027a07fce5b058e045414f8863058207e40fa81e703de207407f830f1da657f43148ec709fe003c29d8ec90a0e0fec73d89151a410fee43182c11a2a3884afe8ec7137e0fec76049bf858218a475c8915802208821fdc3fb122913fe43182c7137e3b4a07fd5b51cb60bec1638e35004e5d7400782c7022a0a7c10a82c10bbe17742f0932526363ba472898a3072e102424095f709ca180430186050022004c00a845909fe0f9c78393691e3e3be403f868501fd396e43192ed1cb65d740d1486390c63af616092929c3f004411c48638582003c0d182c910c626f41758047264a3ba41f78dcd121a21a497d8f2d1c69218e0d182c3059203f400782c10bbe177470f8ebd2bf24c949b48ee925f6218c71a4e1f83460b0c1608e1e90c7218c4d54e1f8c52003c1208223062a04d404f85dd26ae1dc49b087f50ba6116c0408221264a00d47568e291c3d4d86314881d03ea0c44383954305754d5e09a9317013d249e1348926a4bb588c7555003858e5592796c245004e01c403d98aa8b033afc0fa881d061e3ab49ea85811e593c7607b84389d73177c2f0863f07cd245629a8745122a553a711c6410cf134f604095c295a32b442ef85e11dba3b5420795f11c45213e01793b0902f0b840e64127805e049c98a83ac8e8b14d442746e38bc2571222fc5df0bba3ae4afc8f1c8767186401783b28873400c9524135826a4972173c3291a7904d621c881705ce04d41789360826b0b9c21c813503ea079c9ab817885cf205c310879f0dc60b9c3a244398b5a117c09a8439092e123404592d88f4314ec0ba46e3826a117c2d686e2826b07d40f387a1026a551c0b955ebaa9226f2aa3c8171c2204d43d081f503ce05d209ac7a1102e189c21c845f0b5a203c40e85dd0bc20104aa3954902c61ec417881350e8a0074306845925b2124aaa3c7a103ea079c0bc92ef24b91e8640b87a1084249764de88168f43551c31381f50bbe079c92e857d00821e840b85357902e117c2d686210f3a1d14371c60d092e1b8c24652b590c6378a6edc0511c8d205e6ed85ad102e203c3fb4ddb88724ad46ed961ea56b16bc2ee85c10b7e2dba6edc4390bba171caf546eb8d7612ec41b93ef256a1baa4c8ca93097a35e221cc439314d21b606486bb0d52264221cc5ad03de079c97681cd094610e229dc1f503ce1e749c3842702e110e6976843906d621b47314439a6ae4bb46ed8439005e5b9221ccddb0a764d5c21c92ed033e62a4b72d6e508460b8c9b058a987d20b0430f93b0adcb0dac4368ed89bb74d5c0f392ed03ea203c2ef881d1bb514ee1b5853a9bb715f419d81711f221eaa29dc86d1e2910e62d681ef03ce4bb40e6845f0bbe1774b7285250a1a148c78f8ee92c4613dc29d8439090e376c75e86f71df20fa42108f071e2a3ccc71a8215073201340078685093618540409570adcb068c738850b0a42399472e842108714d5e17196e49d671bdc37c86fb26ae3acab72c1e725da07d40ba52ed85da4bb256cc5671c0121b62f0886d0b5e16cc6f084bd159d21b62ee85e1159212f44364ac9959216fc56c52eda5da189407e445f88be1774b728dc506d662a2c55c04b008d62a6b7298a78b5a079c0f79293263603f40e658a58a4654ba5f4cbef0b662fa26e9c32715d537166e285bf0b5e374ac50d8a116b616cc5aa58a39d720b1c7994dc59b9616cc6e258a18b6a171c6e9571d99ce33b2b72c45f0bba58aeb1585c12dc958ae5aa85af16a1563e008958ea5a31be437d8efb9db6588c756445fa5a2117c23b846b1df5117e782845f1e254b462ee85e125a258acb8e8ee509063902b8ec47d08fe393ab1dc56d26f548ce19a876328c61ec43209411047205dc91992d4a7971ca42e487e29367206c40686d30d9e1cdc3d649ad936e23cc4d9894927951b863ac963a8bcf20b499989b3136e26b44cf896312da) (ReplayFast.packedGroup 6 0x3c1758047001217e4b1b81ef005e0f1c4fd8907259a18641d8812501ba079c040c0810cb61dec7928ea125ba3922092c1ef005e003c1e389fb121226543be97910df2020206ec1ef07da088406e816f10c649747634081826a07bc017800f078e27ec48292650c3202041f680ff0cc2130c37286fb08bd03760f7800f0c320fb407f96fe801304d40f7802f001e0f1c4fd890524ca186404083ed0442002478286e50cc226f4783877b0efa3bfc0b78ec2801304d40f7802f001e0f1c4fd890324fa49dc04083b107da03fc09286e50cb603746f7849b137a0bac1e68f330012130c2fd844081bb208440781350dea003c0f783a7044220742f080471dee090493580dd1da218047088f870f5212446f541259042203c37a800f078e0ec40928047048207e409a81ef074e118424884bd1569118609a822101fe3e1c300829d0dc6037419b8ec083f3003c023822303de0f1c11080351042203c37a83a701fe07e42f08dbf19ea124414e8297051e0d949484125826a07bc017800f078e27ec4868885120649dc04083ed01fe37bc175849b024a0f321e3c1ef026a11cc22e8f0503de04d423a84730bf2393a1d8c3ed03de00bc09a846125fa0fec007861913f65f841d8845d078e57fa230c3fb08c2241493283ed03de003c04086190cca003c1108035026a1b9410e86291e6511861108f9107da241493284e108c207bc09a800f01024d0496d877d0ef63c94110816f1da113860f7861f026a088493580dd00b63ae4316800f0cca199c372877b1e4911860f7861f120a49941f6813507f6003c0408e250cc90fee7c8822087db07bc0178115026a088407f85df0bba17841f483eb08020ffc1f695f11de2003c0b7853b1df2149c9528f1d121a3abc44295f92aea3bba1f6c5e10bbe08841f495f1026a07bc1f584731ded0f1e2fc8f04826b0f1c09a84e103dd0f1e0f783ed1cc60f1c110816f0a763c54293861f005e3b1409a83e901fe07d440e93870ee24db478496231d620c3c759888327aa0bdc74243ed878e059411043c7878e3c2a09ac3c7026a3c2a0f3c1ef0a1e18646e6890d121222144ca809e826b07bc09a8221084e003c30c8165133504d61e385df03ce15f4785409f83de149c01780ff026a027c2ee92a11b7a5bea0f3c3c70442079c0b78f0a83cf07bc1d38221101e20740f387ad02ca0fb426b8e630a221e821f6c221103a203c0f387ad02ca1dc42ef85dd07da13dc37b8e6303de03fcb758f1487db07bc07f8135013e177478f8e650c3e4ea401785270fb62d7c9d841e7878e07bc0f3800f0c3224dc0d141e7abfa03fc2ef85dd0f3a3c5c0f38cdb19ba136466c43c787f60f1c29a8f0907f607bc1f695fd2bf6588c78a8eb110c6398a1fdceed07f6088406e86011f0e39121fdc3fb001e011c0f78619080a088404c802d00a211841d88909120a265493292e70a0603743008ec5185e38441698f151cfa3ac2281c00f008e07bc2028619005a026423083b1120a49949738ec112122654028855f044203fc407881d1c221ea477c877b1cfa29bc1698eae87f708842f0947f1dd90f1e1e381ef07da0fec73189370c3a3c4a1fdc3fb0442058c762877f25fe3c521fdc3fb0bbe37ca1e3c1ef07da140c2af80ff026a177c40e81e719b629a41e38d05123e5d2a281c55f01fe177c2f08cf103ce177c2f08de50ada3762230c1ef074e141428189ff2bfa376a1fdc1ef074e141428195fd1e11079e09a809f03ea079c40e85dd05e60cec2eb813102e9087e5618dc1097a2ada0f7d311044207bc76e926b1daa3b643e08ed709360fec10f8ee925a23b9430d84610b02440411081ef1dba49ac76a8ed90f823b5c772821f1dd24b441fd861b08c2178424882a28b03208440785e1001e1bd41fa858088c31184342849b0442208440785e107d2109c00786f501021b944fe88992ae2216400484408f833b6411081ef1dba49ac1fd821f1dd24b44b1b85f91d363b9472082690d0e24f4213800f01021f044bd935e927b3b642fc8e411dca11ec10f8ee90c3658dc74d82690bc22a8436d959112f658dc74d8ee50d0e087c774861b042617e4720822103de3b749358ed507f64b44939896904aa18b431c8273282239fa48fc33d062a0ddc66647458c16181433c43c78442019c09a874483df087c282855f1dd24b44110806701fe04d440785df103a17841e3800f0f52185c3bd81ef0e5e377c4c99265246e34f43a2c0c9264d0f1e1e38ed8879315946f943c78bc20884a3f83c7079114f631c89688793087c282855f1dd2203c40e8ebf0f5a1dfc70d43c7843e3ba476a85050a7a126c76b8ee50c3617e472096371d3601f434382130442177c0b18e5d00562b1c76a83fb043e3ba49688535078e0f249bf8efa8a7b157c07f880f0bbe20742f08cef1bb2159cb7a8e1a843f088407f81f50bbe079c2f095fd13ea3b6c10f8e410bf23b5c29e89bd28fe3b543a2855f0a6a05d476c849b1d96376448f856d1bc91d164de89f513ee3b722c0c6e51b31087eafe89f51db6088407f81f5103a17844fc8edd043e3974028947f0c423b5456894ef02c616041878ead11a64f5448b893d1cfe36c42b5874495a327d476e95fd1db61784110947f1daa14d407f85df0f3e247c5688cfb0ad63a5a568c81d2e96582476c491f826a027c2ee873b123d)))) (q (q (ReplayFast.packedGroup 6 0x1df488550a3a5921eac3b1823ca0471a5c811509f8d363b0283fc1091b9940b63eb9582a057124424b844b0bad409e7b485048aeb21142ba5023869e098a809c5dd269d154e22488a4894f154c25381eea02340ac3be902ca007028c59348bd908a22f265ac5bb07c9079e65a81e69fe327d411a47f38fda1fca7e3d61109ed3f0e0f18ac325093e8676081f49ed3204c1a5830e9e7f15dcbd94f339e663cfc20490109ecb0d9c1ae80e38432086c00980e29ec715340f74e7b907a14126c3c2190436004473d46af8d5e28926bbc32f284510de6bb8d7f086e361a7a7c3b104753cce7fd900707fa3cf2796ceb9244d3cae29185089e4b142429392149e431f443084f1f8eae1da43084f1d8b8e2c7a78cca11152658745674f1789923c5625e8d6e9e27081cc4087ff1de93c2e5498acd063e29e2784c03b28492b2656485af0b662b3a783c5bf27693c165b5961d1c013c0e39a97a69dff1f543084efba026402c1f88f468f37099c304879a9df312ec55d4ef7a41a1df49044ef1aa2e4872777c4910b9a58a2776c5932c513ba62888527204d3b962ee8edd87f64d3a76dcfc31f96143c7e347f38fe607d276ccff10ef63fd276bc5db2fe21242769ced31dab3b54291852522e93b568b78527233d3b4e94490671da314848394ecb9c02171c5b54ec98b7e2dd2763c5270a4a473a762c51d0a3e14648ed4ec39d8642147aa83f121193b0e761840907de3d3a761cf4d07fa41ea760c76b0ece18421c2c38504b60d3447a81ee8b535db42d44ac1a1ae2b0234ac69503e92b062648ac09d7f42a48e9479b8c1a1dba3c8c7910f3607d275cc5270a4a4762398c20b0e61044e40781129d6f0d340f74a019402180c7c347d98e1e1f6268ccd19063635aa759c1e303e22b0c0b8455380c6154a758c08d01b13abe0168e4e9d5b47b4a6a8f9907de3e82755cf631d5644447b24eab87de0fc47b44da19b422d1a750c0a9014e283274dc0a316793a660ab816103dd3a5eb178fee9d0b5c1c7fa454d885a15342194e83830658ca73fd28b12b139f604380b89cf7180411d4e718476062c0a481ee9ccb12d45484e63902620243d541c1838206e40f74e5d956e2abc38f8ab89cb7082c9374e5191ea1bda1f0c54d07c1393e30c93cc9c9305a40ac85de9c8f05a40ac81ee9c8b1864af197e09c87056c0b581ee9c83177c05d4e3f831607ba71ec105004138ee2b089c3291a14fa71bd0230fed38d6bcd8dc09c4b23d49654e218d8a252a70dca3f14760c7c5264df39be6597a708d76d0b4d383ea678c5a9be7585425e8c569bd7207c40887ac9bd3024c04784e897371d4c5cd4ddbaac63c644354dcd88be0aea6e0c69508b136f62d097c49a4b289c25e8bd894eb29d425e8d249137226c5464db1899e5ada6cfc2f7233534f6bcd85a89a431f2c0ce4d15870261740fa4d05867a21143d64cfb832607ba678c36d08c20dd22d2c44d0b49316eb3a8c5f0ace316a0c9c1970326008266dc4cf2d4d332e2fb87150cc5154e2a9949a87f30fe48f14b9da8c23e725cdc22506424a5a5afc4cf28ad2b460f19438958f0e0c0a281ee8da30cd43b1857b107a5fcc3d6866d0ce61cd410086d124651046419820700d61042561c12d0266034a1d2d797074927fe19796be93fb0d1c96f41a38b92068a4fdc71f0b9257ba4fcc0d3051d27de13d869893eb018402e81ee937b03dc16384389337013412283fd2e69264e30b924a927b187c9d94937858e4ee2429c52710a64c54c29491f8ec215e43d64509923e1424851852120fd1426284850b2111247e84f90ac921f035c9a348bd8ec658e2457c7bd224d216610787630af64bd2412c0c90d76367a2bac7610aea1ec2410cbbb173629bc18f8b9c80130024c4f45bb801216ea321c0090c851cf6004873c903b002445e480f8012595a3e0c0092fc91ece00497ec8f430024b3547318012602a2cec0090b391c06004955c8def0024c0840178012005a371c009251d1a1600495ba8ccb0024b4d42bf80120afa316c0092db917ee00497608bf3002474145e180125aca2efc0091e55177600497628b030024380453b8012441a29ac00927c11416004976a8a07002479044e980124a9a270c0091e05130e004931c88c300243d9445f8012517a220c0092a010fee004950e87db00249c143cd80124e42146c00905190f1e00488ae876300249aa42eb80124ba2110c00925e50806004924083f7002494c41f98012243a080c009020107d6004882483df00240fd41e7afc62ff20d1c8292cd904d60c187bd296d03fe100975730f503f61058ea902e90376194856d09bd027ebaa87ac81030d9410d4051aa126282004c221001202047c88050810300240f78221013e037471b96030101027e04f80dd801244040d1409f8012088407f81f5103a178471b95fb1c8e03f49778d1528fe38fc97f82dd1c8639441878e3d27aa38ec17b84e90a6a02060b28e48808f56541d6400987f60022007c5fb0e6100261d881ef005e003c30c83c713f624344848907110a26549668009086a58dc2fc8047048204d429380dd013e020209ac1ef0c3204d411081e703f204947998e111da107e61108e3f1c2239420f3c2211bd2384474c4047801217e421a813503de00bc00783c713f6241c9668619137a011c7998e511bd2049637292dc808f) (q (ReplayFast.packedGroup 6 0x53e473f563bad1e598c0fa56398a4e26f227ec59709f958de16b82ed1dd51dae3b594108cf318243018678a3a31dac3b68ec1088e0f9a853d1d1214e149c90f562f8b8216fc5a6562b902620243d45179a2f2319ab11c4d318ed587e5c3865b18f1585676b84969ddb124477684969223182c4885609955e134c6e3560389be2a4aadcd5b92fde134cadc55ff9d0212baafecbeb09a628a2afdcb5709762d3aafccb570cb62d62af8cdc917ce196c6e355eb948e12f46364e4588023912665c617199534564218d148da30e0c36841258c2a04924dfc403137d3fee2898ffaabc716d4be7452d8b9214b24d6c5b713594f4625d93d0abaf0cecc3f5503905a61029b6c1e330a941fe240936c8bc3082c2f04ec7ad1a540a746ce8d0c9537be1f58dee90a7147c76341f383e641fa208c4cf082115a60178852896f12dc2b447c79cbe1f1a493c02d124d4bc610192f08b4b06642d249ff828a27faae6c8332c754fbe25f93ee8f9f107cbd741958f9e0652a82c2d7068e181430196ad04cd0ec611183b0912707fc44953bd83fe4ef2116c21104594f8e190976e8dcf20c4373536d8d0e60b293ac51326d922461bd8890a4e320c49f147e790521f9a919c20b2e6d48861219274a39f12b4875517da6ce264278acf15151d4206a6d80d89cff116c73f4f2ba5a64b7222ec45d08e645f222ed18308ba462a28ac5151e553b166dc84bd155d36166c28ec52441011e01780469b0b473c8ea8525210111c6238950485cf0b9c68f83211b091cf6046873ca39b0cbc9344f2b8a3648ca6bad2710921351e4ac8bb2998f05241874bcb998e2f2c192954717d92f2e5e583271ae9331e5d09547198d11de2868f2b239911c66a3847108ee45ca8c3c609003208e2746c41d1d19346668c83172d55351e8c5916908fa461a23cd3691a8e11e47f455c397fa5c3c5e7518188ce4602a82d19d22de11cc8c34583821a07ba0cbc01d032e160a5a0c8430f552cb65a0832116594e567be84811f1948560968174977f2efc5d6831f178d351e9b4916e9a4733546c98d471b2a23546914f2590521c843c246978c1a1a5c3b781f48d374bdc34d4d1ba42a3c949ca8508815b541405643c99a3615ac2b883c887f70fec38040ad815a16fc2e08b5aab7720b4b6285eca8ff5dcc0a3857928fe05e2acac7612fe5560e97b81f49e3f3c7c0fa557982460882abac03f05ba0862799c2371e6608d2ab2c6cd2e19314e193954718a5114e0498452aac727d411c4c6b8ce21842625cc69189631acc1f8b00aabb089460d478990661c9c3c4963aaa9f1604a4453cda79a15ac2b68c5eaa8f0c8c1948a6eaa871b2cc35551182625e920fdce2f03f5543e3e581f4a87355e496e53e1a7c250e42b08c7ea7c34f8463c5509826604b40105501a63249a2a77c8432fd21bd2707c55f1c1d5356b7e86f4a96f210c42897a70de9526eb808c53063a30faa46ce2f0dc51cde42186f50d8e1b2439b97a6a8c31db42be545f844608dc1d8c103076150e62b693e18ace31d29ecce2f07f54f3662c857118f14ee639c92f6a13b5cfcae787392139320e6418c78871f1c843dd838ea76b210c37887951a294ece218806302e54ec6300821aa75f4d9c62553a9a196090c7be409783d2025c0a45391aefe0f9a49cc63512712d1e2e38b469c1718647058660a70f0dd41b89383855a35da9bfd8012c554bd697a8aeb0b7a2bb297ac5c12d3d47ae21686432d3946a61ba83711ed24bd239fc5810e7d102e38f8bda87f3171cb1e43f387f20fcc8f591a907ea47421f9d71b07e6102a49cc61912720eaa782cf051b094da6b8f918708ea3fca9b0c6cd2e292ed65da831f17994d7ebaa8d14a6af175c24b4bbb870207ba410cbbb10414d569aa840d081247029aad209080649529a0c5231e594c765788ae5063e2b9a411c81110461bd25b7c5af16dd018e031814707cd4c56b309315081a100c8b8531990165732962c01100324b1410e53159efa10047c552f5855a0d5a1ffc3ff07f14bce16e95e89c3f086c10c86011c3d4bbe300860b0e7d49c622c859b092d479e8f391c107de48227fdc0273139135623984d525f92f061298bc09bdf1174041c68f01050b461ba837105a240b245cc61d0a421f7cb9140838106126c9388dee820323d4010810102e90ffe45c83f307fe3fea976d1731fd209a487e52e9a1fe3fbc134918aa5cf14cc2be52df87061844760845f2b954b6e9b38cc487c316ec1f081ee9e671804ab54eab9e663aac1348eaca5a3086c10c860300261152965c2d72059394e2288e5308a517ee7b082691f1916860a283830eda544c2fd81f5021e07a42ae85a109f920864108a6f06525f2a964cbbd17aa0c7c60652bb85ae0b8c18752a7802250123b7c63d0edd4a661bb8d70a0b74a6416282c920b54a6684d82c322954a5e760830ea51f3b04a11528583e2078c568842702e949ae1b8969706e949760489510a49718947c895f302ed489e9b195e9244d10e629384388d371a6c308511186ea44441b84dab888e1a6a307c09104cd0e8630783a11b554906418878a9dff0d5c3e88efea4673b1485652278c8214ea90ec6a926b547b640d880d0f59044608892bca3c718fcbb34f21870207d40fc8f20a3b71f441ab509f9026427a75bceb70cc9466e8b4877d238544461688356a20f) (ReplayFast.packedGroup 6 0x2a3c6a0945d1add2f0e5ca8bc304a65c8274dce9b1519220e6ce84bd15551bfe79c8f371e7a3d0c37f82f70a22220ac3fca05097a2c0a501ca0315d6028c514587b908634542fc58559ea23e4c7d689bd1ee561461039400b05b1204c1657f5944a5fd451b4ed19daa419c7689078a72b4e5479d4bc197823fd2c20d17130a23df2c1dc2c7224160b6016958a8e67246c91b96e50e6600b4343958a9a4b4c5469257d98db64c547fb8a271a4b5f645f74cdb99b63492969d2d3075d56fe36d8bef303a42ecadf9810b03b48dc39696e50e66187479597e0b0231b6c5f797d9145142ee36d8bef2fb2137c512409783e2025a7accf59048a08fc85d5391817600649c857d9b0222f040708f7d2fb23d6a5e0cf3b1fd200a45e08fceb0233e2c0708ff4b01712f45c24bc18c6a3fd47278fe88ad345bc8cf90730ad244a25c9cbc117255fb6b6997ec9417029c05496d3141558ee35685c320613d8e1b385da88a3116c98c897d12b24c24228963b0b363d8a710cb8f16ee28747108b849a8332541298d40b00b1f341b652cba5960dd2c00d1a321a6090c7c74befadde46248b490cd2fb23fba5f2cbe514522bacc0e8beeafdf48dc39982690e595fb657e80a5147d5f964198f28afc72f945c98a29311a2baabedcc63097a290a7b1d7b7011e3d8a840c6f50d8e124484080931ae9420621688232f6e16ec2a6908103dd3bbe7778496a30700eca9c968b24d546064c884bd29fe0c7c69a4f15a3063c5423e9180a33b16ec01050d1a34245cc868912b2fad460e8b9919d08ca460abe7cf09007627e2bdbc6f5085a16ecb585105ada62dfa7fcd1a5220a45d47c7907f1ff15c865ca8a2d28ba2fc2b7ad4e50912072cb6f4e2190663882b6fc69b2f365bd2716c61d1c5a4bf291bcf8d21a2090c8d04f15a2de11ac8b344f78bba13da5e4c5812f552b4e569923695232a4478a4b9f9ad62f245cf832517c13796b6f97b69bb312f46ec856d0ac23792569c56d0ac22b4a6ecd4ff097a159c6ec549b8cd619c4b28979b0bad117622e91732e4245a20a4d23b046605449c8814892a3006c4a84fb7a9363edabe5c65d190d5ebe6348b83064230dabd2d7a50152029c50857a596a2028c5575797944e028c5744e759cea0d64a4756fb85225beca47579197be1aa45f155638762558a2a8c5511db95dbea7184e087bf192c1ef576baeae05da5d1cbb7179e0c5c5d157678d7e05dabb1c84726115d865c78a1d16fe2e045bd8571099e0c7ca2b5695971e2dfc5708b7b17122e4418f9694aebf1b2cbbf94b2aeaf04c47135737828e3c3cbb3823a996b32d42575733882e1242b98c23105255c8e5c78b7b06362de2aa3c395204607d25d8cbe117620c6c5cf53c383c64f0a3b7c6110ede1a42510ca2114691abe9b386ae996b18fc65a4d6baa8e35ac1938cc4a4a7494c2194c53aa8e314c60f425f84be0a3ab8fc327063230fab8dd40302ed098e34b8262ae1f1b5c25880d72e615c1e4ea89d7143a2b845c88b7d27531b0c978491b92361cb49d493950902090c86856abad562932a1ec3fb03dd3b3e25780d528090f7e8da83df1d9e191c1884a038152029c5014b4b95ae2d2c45180a72879461e36b918697af2f5cb80c4c9144d5bee14883591ce9461e06b828e9e8b2ba45138be329d62f62396c72d1e8a091411f8fd484c309ec149835904c6461c13056f58bae123405e56e5a75245c24a8c019033a27d22b9c53312a215ca023c00b008d5b762ed897cad8b572c93f56b7a9f20a5ab59c02900d944b630c861d234144ae014802f1e95440e83a91712346218c89550f386ca0a7285ad077209e09a47e04fdda25a43cc1348fdc8e67440c7b0824321691cb67fa8f3b04863f3a2f9c7330be61cb2408c4351021473e8e78606839f1aa441581cead5b262cb4f56ab897a31c2b13c1052c4d5a9e14890ea9db33b647fc425d84ba0a4ab51c63512d151be13f96a2a51b51bc374478f901e089415090be8c9327d4a0242018f2e1e3c100424984925d7c17f4557a7f6155694f923b0aaa155c324928c840308042c09888ad3f1aa4374569b8dca2f7ab4bc0a31c394da64228843053948ae08482bc88f311e49b49168a38f3a04254508389a628d25b7c5c10b7e2dba280d22b210614642805083a456471c84145158a2a3612b0ad34509594dce89d913307de451a987c497092216646e0523589be358a626cc4d07c9359e26f8d66a00b60ccb0a48ad934a22b412749bb905a3ca24bec9bb12fa4012548c4c909662a42802d37323b211ec8024ca19942294a292c5250976134c562509f89f611da6f6d6b10de9346e1499407053931369878642902306142c64583897a31320e1c1c3037607ba0dbc1bf036e07ba2acc81b213d149656e84bd1bd9053e0a78559083a1572084c1090b05142640f88110f6111de68d85090a4a11da6decb8118be196c62e44518d2211421fdcdbd07f52eee91a8707021b04340848bbb057159d65379675173e196c66f56758cbe5ccab36c69108ad59ae41e87aaaa1f00d46868c2f0c521eba36cc8412a1d1a5636c85808d231a4434a566196d2134c508565f89e25f6a86bcbfb09a628b26dfd0d7156a12f46df56578992131c51955c5ab8a134c25d8a64a11b0fac846562b8fd658aab11d623148d3e8667484d314c50e0e1c18fa09cff))) (q (ReplayFast.packedGroup 6 0x1c6a62bc83f280d2ed638d8bb517cb0a4c41f8009280d2ed638d803900120d9c3998bb517833fdcc084bb586ce1ccc1078291107e1b6c22d872d1cfe2cd698490808e67083c1bf8e270432214410d936315a20054399860524de3cda514c4cf14512cb65968329063a2cd25ccc0e12de129de5da8bf48e5b1cb45e043e187d20f84bb349b18efe1e0481b491b9a5e12f453b471b93621c6c48d80390012176c98c897d24d22eca4d8d7670abe0a44423871b123600e400485db26122e645f289b1086a38843968f5f090612048eb824121b52f96bd793812aea13d25cccc4b14062f94b1d8c0d146e52145cc4c4badf63d6238dc0390e36125a1f0c20f06fe5bec35f8eab26c62b441f04c11840e521a5ced16d1d351c6e5ce891b00124c64934871b18220fa4bb3931d14425d84964855f0146133c65a471b80124c649348039173a246c625970b001200e45ce8c4b09224c6493485ad123610cc2af85d7088a1c6a625c20f108e0a4498490811cfe3d12195cc4b1a560cac6b54c4badf61afc7ac84f518be0c8461a4b9daece157c004891b00721cb42d6931924d22e746088fb726ce2cb40518a7306422a6a608c3e9041e1afcb704b9d80124c64934803912362e7441082e71dae0bbc35f95be973b124421a820f108e0a44b7d93091eb242046f98c1118ae2bfc5ce8c609237360401c80090db6246c62585db08f23a12625d7670abe00e400486db08b63494bfa491b9b025d9c01c80091d32176c396891b0abe312c1ba86bf10a23b4cbd24e998072125c35f8d8115a200e424880092dde16b4bb3855f0bae5fc49dd88512e4245f26c0c6bf1b0139febcb8b809b0300e400486db1b0211e473f8e991d0b2e0c5018bc19d0a2f0274cc47900121ccc4288ed32a1a600273fc0391b02125a399c6db0e5a5becbf787329b03083c1bf8ad126c649bc423803900123604bdb97d89b0300e400486db0e5a5bec42897ef0e663b5cb904d479c5e3a6268cc83f1a3532d698e8a211967080ca4381d72c6500e605e8039091a2f76045979297872f745f040399786002441180391cfa52ccbb380851d312f0e5e194e497bb2ba43178bdc97872f0c0048c4facee346c41f918297870024107817726c639ccaa0848915a25e64b3b81e52dc215dc8f5969d107e182cb2c85d6937b20cc3c1432596fe2e3c1928b78937712446a348e59d8249a2432c2492d7d1dbe9b18ad119691bfe61c8c79063e313a357c29110410eb647a935286c3170426f41619a320d845374009801205841d646979d660a3a1b0ccb3063e33120f2c0152981002637881e300120a4c147816103ca1bcc312925f0cf6004cbb74161a5260584195c2d727010586a0192931c5e1bc437986710cd65c6c2bb800905262b4414786970c22160420d91011cfe05840b88141202653e42af864d24be004c133835f1e420d843a5832b17661bfc24b8a212d2a4b2498e85ad0d5e5b4c05194eb17990cae8378f19040e0caa0b0d2930de21bcc71786710cd65c6c2bb80090526078c14786970c2217742c0841b220239fc105816103fa53e42af864d24be004c1338f2106c21d2c1958bb3092e16b437f871b94424b2498e86af2da62f34a7580a32de51bfeb9082e6865741bc78296af132202cc6c040098e36002494942bfae46098eb8f8a6f0642306a124c0b7016a23d2004c20f00124bcc9c04009aece1bcc378837f06ce2f241ac83650582106c10796e70492157c14882630012176c05e897d2f5e500c2ed897d02e22b440a084af20260afc37f8be48013083c14886f30de20d641bf96e704c65d9c1b38bc906ca0b04124838708b61dbc004845f2202619c24b85ad0bae111422694032ece0fa42af86db02e223d4011832b2e0e5c8463d9339188a2c144f189e50d866142195c6ff13763d4c822804b00e22194472832b05ee417487a913704d23f7a4ddcaed1786028c51646ffae423dac99c86ff047e4b7c86a90c3137a410a37fc6ff01462db44dd8b5c8dff1bfc79a52df847e038496f5339959a0c8453c52df9fa23ef44de8fcc9ed74b7c11f8fbb1e8e09a47b552dfa17a43c47fcc2691fb10926124871b841e0eb6a0196e08493083c12494032bd1092638d929306fe1bcc33886f10e7e092410796e707d20a4436d836506b202f42ed82631fee3fe492f95f305ae008c76983ad18c940ae08285f88493092438dc36725250926338866b041e0a4437986f104924e0493495e925be1c2c08282d90e363a941ad902a84930924949476f8ce219ac379876f30ce5bd42465019a05a1a64a17424986fe1bcc33886f10e7e083cb73866b05220d941ac826326721844004845f04923f76880849684930d641b282c108b65d9c33883e90abe083c148837f0c9a1b6ca4d84c30e9644047fc925f2be6008c0b8906f026e0eb4b838c39203209221d6d2ed1fba0eb430f8863120e3f0483b904f259a4b7299cc6f30c1a40ac3b796de9d433a8499c56458efa185c7fd539180764e428bdd84122f6612a750cea12c89255655c8aaf150629dc5588955156547f623a91fd0a224262c46c5470b39496692c92dcae4341bcadfcf53047e4112a2ec4cf14bd3d667af872d04d23d629a4c8431a353d0e6a084609e6f4d3c8374f03a62a56fa6b7c5db08f1350636386c91e053256b698c952cca1ab49a44c95992a) (q (ReplayFast.packedGroup 6 0x49623d81248db30354a4c469386fe1b6212fc0cf04bd052e0a5965e85171a4c1454755905a1d523eec8290fb90e8630283a09de307fca0d4eef873255c238ec3970e39224e1be88929dd3210c9af4e739ce6489a436c4bf10d91e262b68788917311f445c481f88065aa2253c81f094d3b6e18a8ef096df2dbcaf64ed3af9205c2765c6b70d7225a21e5c3cb09a63be2764c6d707aa154a2f9c9950be50f561ea8d929d8358d4a3c4eb3a8de07d274dc36705393a6657e8b0b19d62812745c0a5148d3a160528b829ae745e426484c714952a666b98a989cbb035c14c4c538dae035c6294e218146308a704c0a7140d0a2e14593a4999f1df44c947678c161d9cae540f981f203dc8a24ccd80ee01d4010472d90161cb23bfd6c92d961dfc3c0920a9973081cb344cb1a33646fa539cf8f1efa143c7c246d386520c845394503807e140a15bc109056d0f4e1e986d309512cd66c88b3519bd32562e28a06973312b48758c9494633a2c5cc4a2394624aa451149479972333c6588947199936fe200908c9b4b15242a3943c8a4b1494ae24d93976a12ba6c8c4cd099e29b26c6c381056d10debb684368aa700845da855298970fbc7b84b939726312c20084031f71360683e909708123d4215cd89905711cae3a98567027e150c39580ae9ad71d44af34d5390024f7a697c4d3097a354a695ca0709a62c9a692c3d30859348e60685c715e1348676585c11d912e665cc84c7245d32d64198786993737242b38dc2992b12ac25480d52df92b065608dbe90bb21748f44c5386aa5f140f74c4b9f3610348ef4bef944e134c5ef4be5899e133451945258a4a1c84a7d4bc3acae57f25e0c833105a20dc7044bb581a2620a5ccce8b246236425c9d20b238610247d64b45b0ee0cfa59ac4d314c106560ca82b686ab07bc1aa922a95b317749a84a9fa42e472428591de937748948eb850f2425255668185b319f921962d785bf1a1d208ea6c929f067d1f7e32d86e88edf196c059410f821e5c4a399c0a501d11cb6409881b103e3c7a086c10d05751c6ea7c923b230d1bfe8c3923b09611abe2b48fa08ba72b646fa4569898e534a118c2310ad10c9662983248ad305142f0935289f34b4c3584471846e0ec43e6847089ab1804304860b1d4a4a3a238c223020608dc11a8ff10762006400d8d20836b06d49b1444185920272040d71127264284287908480130204a5b8008813b3e8c8f791af07fa477a040c08100125d9c3c98e2f24be4a4c009809c8103440400497670f3a1e4c2bc855f0cea19bc334946306fe083c14884c3103a1bc4c2e979b302a500c94980810ede0b5c2eb935712fa11dc4aa82a317ce326c0359854886f5e6c2d5409d8de2130c14994e30d2d00e63788d148013002401c809d06d234620e2c0d30525027601c9757007202741f4816184165b8204ec039001210dc26a809d02624c6493482bf02c22ec40e28c4a813b135421b809d001200e4105812b025e11c4411843302ae3904220882304165b9c42381b52f6d135601c843702621d0c097812b013a082c00484f908b611c46d284d489f313e423c97871e2913e63a1950d09ab60048d291752346434c7c786150052012cbbb4471904610b424b81b3016a467221bc09d0072082c9b181cd2636027423884370072082caf483652e1510de01c820b26c639cc568926f2bd210dc01c820b00125edc3578847052510de01c836504160d7c0bb935326c607341248099028605047398ad124de157caf480092cee10b4b58803b05de4e44be788f50c160f4c0458edd27fe11dc37f8f0b23025b4c64a843688e3027426a856900724d4c1059363039a0924af4847109f20d6c691456989aa00e404e836509f300e49a9820b26c607341248e7315a249bc0bb855f00121b6c2388d8d153e36546b18d93246a47e43ef923721a1135601c9353041602749b181cd0492050c7398ad124de067c004967708e210b4b5884d50e865434c00917520f2434c7c798a5233d1356739936315a249bc251803b27220b5c47a860b0ad2022cb088dc487c35fdc5f341c79db63ba4800900a813b0f840e3809d088300e400493191a360a4c934880d1376208434b835f2689027622081c72ece157c1f085ad0072002436d8ff717822fbc39696e5246e607489697e10ba6240c2bf927d10a24ebcc00950d1cba0d7c5cc809d268a110c7c04441838e5d9c1f085ad0072173414986db0012116c39680390416157c0cf90bb1e0612445f796e5246e3bbc13e9345005a126422084d50282055c0a38b9909f23e14ace8f4a838f0f8438d8039038e4d4c0a080091a360a4c40697ce8e3700e4432931a87c30dfc01c820b03922b440dd926f09ea072c423836500120f8415f8c4b2f6e2ec21f0c0390396211c1b2829100121ccc01c820b00125f6459a8bc086572cb498e42e785ce570a131c57d2ecd00e65f282630e3600e4004832b168a0d9c15f883f26120f825a2c26300124c52472c8e52e15282e50597ec84c7002438d82631a31114625e8b4486574e0493487672c4e13d2131c00900721c6c5da826306560d741b3820f05220dfc41f9319261249a45d882bf08a22e4cbf1426386ce3d9435f8f5909ea098a195d7670abe1c6c1ae8367041e0a445da883f0072002459a832b1cfe2ec45e193810b964a6cac34be597ca) (ReplayFast.packedGroup 6 0x2c1c9518b0290d7281410380b115fe1ad418a833d15fa4fac57048298876129685b8b04887728140588aff0d6a1294585843b2c1d12962528b0f105220ec57e833d0de23502414ca050d962c0c06486cd15ea081c0588aff0d6a206ca1a8ee1160e0f0cb3844a5940a1b2c58180c90d9a2bd410380b115fe1ad441696bb286a0f0cbb98b068163206c43584a516161b1c364987f01622c342bd988728fa2c1418a833d0e6a42dc1bb8afc816321acc3f8b0301622812252c6db094a21ac5818a05097e02c60648207105202c407544a5961a2c2c2528cb7160912965858b0d101a206c2bd8a050f621ea418a833d06762bf45828e9909a60ddc2b085ad0b5e42dc5838b092e7e1ce4b4c939f06da1b5425293f2996f28142bd864d0d6a206cb0790b705e64a4a25dc837097632dc938486b8d961b5c14b44dd96061b5c57a86cb161620c435a881b040e04a457f94b1160e159cb23919915c102c671b820710524c0c06488330d6a591c4a5895b125212841e1804d2c8e257c4a4807f004a206c4e789cd2d322c1c58287511f6202c426e886a9f6316f46b58afd01ba2b8271bc56d160920a606486b5103621cc43c892912c21284b2383c30ace5a64583443b8cba2b82215caff099e281220bc41708560ad458584d3140910ae9188b01088a2c242428487160a10ac2108a0509a62c2cbad986b161a2c3c3dd9880885748c45808b05076a28142698b0b2eb62c342b6902901c2381c7d84417895a12a450283c3040e133c2698aff16160f4415a8b07082a106420b8b0530d61584587940112be2524a138af912660a4a15aca05099e2bfcc3f86cb24622c0415a8b05085616b42d790b716123d14c31442b95fe15ec5868577160e1d444198b050abe1b2c502820716025c944af895b133e254c1d2986b161e3bd418a842b114a60640f181f101a210740b894b3092110ae21a844516121eeca4043a58abe522c326866b0836109c3c5890f062a08e400442b58d9628141039231160220a41d2864d0cea2c34215841f1e3612a421a8445088e0ad458443a5a9161b2c21483d115c20e94bad8b0c874b2c1c50282070ace5c944b388ff2eea2bf44238dec856b1b2c50282070c9a19d43358671161a18442158077083e364c1d284af121e2c1c9d28567056a5c9457d921512b510ae419842b2ece0f4418a8b070ace10ea414c6cb0b5a3dac717977f29664b64a0a8829086648e4bcc8671190a111c308883f0b0238da7b5c5ad0d963dac247c445091e52e41e983b52f353dae58485af160935ae6b59235161d35ae6b585bd160935ae570836715ee0c9c4199231140a081c2f68d6b1616196c7b58727160935ae4199231040e17b44b0887906ce2bdc1c8829115c22bd419380c701da019c035976715fe15dc5838d6b160948d64198a05040e48c42e185ed12ba260c91a8af726861ffc57083271dea2c1291aca05040e0d6457d87bd202e2c12680c6a70b8648c46808a04a4631324502522f89be35a2913cc0f2aba2de2912d0d52fbe4372759d4e31d65095e3438256819700b40659454a4470da41495217870e0a4a90ac953283111ae8e091b108d646f28f9c47d23e5484e07680c3095d47be92180e882174d3c9a8810b02e947a647a91d784ce099406986f6a3930b1c9f251c784f60984a4751af98ba134c520519f802a006c03c43db87b6156a8cec1ff10d9401e8038f73228e1024899519b900a569267ec5b519f9460e2668b0aa3031ffcb3f4ecd9d9a56a26ebd6d315f9375675a8dd70d5237522a4c5491db93706ac38dc10fed1d063ce8740a2fb505c0ba47419222522234ac74131121e5c34a5179a7c25c0a8b7c14124291dae185876b2845442e307828ea1eb0cac1bb4d1fa6fa49022f8c5f106460c6468f445388a6256286dd6150e354346a4e92bca177594ca108c30a16f17042df8b0ea1430194010508d9f560914904508186ce4c6a822d575257940d68b7919120e540beb698d688a77088c08195e926c614ea6d0d1b528c615f2619c323063230ca6b3c7cb2c210d4e6d08d66812302441a995d524551576396855c9f433b7c7d091df0c3647727d0c6150c2e478278ecf1d0b863e8278ecf1d19d9401e8038f7908023dba803c40d080644d27b8c0292a5a5aca3c6c78d1ee1400685b826921b936f6923925504d2442a3c6cdbd2ce65f2a229c59b08a5120e9fd828f230e1e3223fc47f200e40d423e902e88ff120c8ee847f2445120e241848123ad3f7e25895c1230d3e8e1c882929f4317145954f8586ee35b27b8cb8f2ce62e027b5c95f12c2267c4c597430f093d6636e95e09e8b5944b3b4f2184fa0e1260ac82d0bdd033698180ed019a305278fd10d00fa402207dc0fb149d37361e891c69b1b36346e640cd818e03345224f15947a28fc527984714993c2e7a9985f01010f56008801b07a91436286916a89ab504426a953e9e0b01d4c454ab18ace2ac2692c5c70b8a2ae2414c66b1a4908f61d8823c8fc320a43f04ce7ae3a339c2d88d0e9e07430c7b98243228d2aee25984c915753ac67588ce50b7e33b2758c5bd0b86340a54fc2871d6126ee54f89ba9587078c0f88ac302e936ee25e85671b75255621690eb0011219643289549dd319bc7744ef98c4a4d52739d4131ce521b6415886c999f090466745158abe1452280c55f0a01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ae2fa91630c2a08ac01a84871fce5cac586912f2622087489c86010766240c9398663219250448e3827304aa43ea331c241171a1b948a545f5a2c62c342438fe7225e09a498890fb2272098486486350482452c3728e44845700d48b184871fce5cac586912f0db608ac134931124be43ec89c916104c20bb458090c90c6a09045848e4e84573e4401a821d05da207c8b191610c2a2c3436d84871fce5cac89786010c5644e41d98903120a241c9269265259a60bc96e86b1228643ec2fa869904e608ac13d90c88457090411595070cc5207e8b191610c2a1b6c01a84871fce5cac1489311043a39d489c860121f63cac1d945738096207a243c573090e43ca2b9c48700762c348978ebb017239f4042829d24be45842b9824504823dec864939d09d2390c10794948ae7121c01d82970172022c8a584ad2b71121e16082ed20ca2e8c243803b0172022c042954103ca54e4586912f1f0e4c4492f86010c26181489c91610ae63dec004840904765bfc95e934f22a915ce89c802f22c2116c75d8b071c860fa48ac84292f321e0428e85732b55121e5d1845b05da41948b182c1033e072c8ae8c152286121c89c802f0a4626844868885000930565d1843503964c442464ba380763aec05d80bd1e1202140db83651f0e180414986cd2f920a3a5a2d3110011011e0238f70961f03848a54b0dab6a3dec1718b45161e4584992913907e2101c8a08b0d22b12c3e5a282e32b6a3dec2048b0e968b2d14bae9160968b458c1748fe72e560b8cada8f7b0c2a4c9489c8fa3133209cc4819273249a095456b90fb238e4322587d32522712c36312863f08365772585c61d08e6100c27c43b3a0ca0ecc1eb851d20ba0fbc8ac8e9522812c261f483ef2db64502583c0312a724aac4ab8534880b2c1c7dc8f9b080a3eca583cb07080e102490f4b07a3be103c8ea4b059016211c5a24b038f7a5ffa580c02f005a3f2a57fca3123112bf68da90eb0e9d2bee105862c8be317c45d147e98fde1fa439d84e10ced2be694b823b00112bde2398e2c95eb133c5574ae1802a006cac99884940b27e414b49cfa9263702089c4f7022526064c09874939b556c4c081bc92df28e4610806b16f125967458c64905300cc0ba41cf96d638040e78df88fc707fc05193ce8f1f081c91e45e183d6063c88544eb82a6178226ec6050c0225ba25bc0352db51296372840109f110ee44e952b29b910ae1ce84ea882f06149c443439c625d9a058c0b116090ad636d829c8163281405882b509a62c2a058ca05040e0d0c2af856d0ac215ac5868b0715fe5dcc0a3930507862c0c06480b1161e42dc41696bb0bda200435d895d1616260cbc687130fc502c63b080b1107a1f1c17981f506fe0e041b64343940a081c1a18b0b082e2c3c60a895f12b6258446d92c710f210ac21d8a0515ea031c57c8ae1044a5d640768b0300d62bfca45823521c615dc2bd8b07161a0c84a90443b86862c2c21d829115f910ee2158af9140a081c20b8b0f182a259c47f896515c110ae6eb8a05040e105c5878c1512c221e41a18b0b06620a445708af5018e03b4033806b2ece2bfc2bb857b160e2c1458687510e3e42dc94382451e25105e1a18b0b140a081c058842b082e2bf41b3829115ea031c21d8b0d2c8e258443c80ed00ce11c671384f4887720fc28287eb0875105e2158ae12b2e515c4ad832912a6105c586442b95c22be4215836715fa0c74a2b442b95f22b841a18b0b107e28140588af70632515c57e842b161a591c4af899f2c9202ba215c20f06fe2b8457c8af7063220fc058833d05220d7457a84710f1e2bea1a1c42b0fb60d0c5868a05040e58144b388ff12c2262c4e789cd15c25dd43ef865b15fa5ba4ba28d6b06ce1adc35c861b10c21c6457b442b961e0d0c5868a0515c2196cba2871f16090d0e50282072c0a259c47f896110f2256c4a988e70db60d0c57c842b15fa55a474c442b940a081cb02895b11ce254c4b0887912ce23fc1a18af912be236c058842b06ce0d7457b8afb29ae2c243498761160e5a8418c8ae088572814103960512b6239c4a9896110f2259c47f834315f225744c1895f12922c3c25b8761160e1b8426b84a515f61ef421544a59a022c044948a0506b22bdc25287bb161250bc21a844527de2c0a25bcb0f108a0dfc50282072c0a256c473895312c221e44b388ff06862be44ae898312be252405881f50f6a10ac1ac8af7094b540c582442b961e34045808845041e0dec4a9883715f60dccaeb8b070eb2509c4b683c30d7a1aec57a8b03096210d42228b09190a39521a1c837140a081c0588145066a471414f84170856083c42285050f6a3da457d837306860b640eb94be88572814b968afc882f47140588e7b0f9a1f2c5828afb16125b0c2d7938b29b22c1a15ac0b1085648c415a987f16020edc20b948b0aa607947b5443b9cf6048c45e40b188762c340588aff0ae212dc58586cb1606281421d8b0d01622bfc41984a51e5112de414843b161a02c457f86b510365b644c78963125e281426e84b71cd62c1c1e194cf0abe5d02414c0b115fe20a458186cb230510ee058842b087520a625c8a04894b01ac570443b887616b44148b0b094a1b24363881510d71cd4ba44829940a081c0588aff101a1ad440d886b10522c142b596e90c9a1ec43d585792ed2) (ReplayFast.packedGroup 6 0x44047c3803b263642c43008007058210247278de32fae17dc31989032096423c46684eb00ca48ec875831512020b5c17a92bd02560aa41f393fb01e23b2223dd311211200047ab847b21621024859861d00520eec36d91c720964884beb8273090228047e5447ba62242241dd90b300023d5c84d9101238e3f2c82580e10ae50eee1dd85092162426c85980011eae156483c91011f9611ec11f904b0db618740a48381238e41522acc5092eba42c2284c0011eae0914121904b09d742cc0008f570db64c448e3908920aa102483f8fcb09074a2498d43bba6224222095d5930d9a5f3c13d905500023d5c05e95932b1e4c44880803b2636422485880211bc6022c481909124fa3a24944857f29ca0dac122812b2159052620184011eae3e4485840578dc60884bb340019f2242c485980010dca426a000c0351f2242c4988908900020fa41f7807900b6423a000d31121124bec0008f91216242cc30a829d000e015c5808381075e415448291c724ca412c4e582410775015e01a90b3262242240038001052e09cc14e8e070c024bec7c890b11cde426c0a4904b00ae0eee19b9078829301640e997c9041e07bc0c58e7c80af09044bc4001a1664c448448001000f11cc84d4001806a42cc7c890b10c2a1b6c02b83e92622422470386031cde000482a93a7238e412c31a814920f2090472789cb160225cc500924d04e6001a0a4c73d04ce01d40b4815919f5000697d9289077600048598f912162185436d805707d24c44844838121663e4485886150db6015c1f492fb12020524241904b04820bdcaa544839c0e180497d939d2f92120a0a4c0351f2242c40a492fa877700d48598f912162185436d805707d24c44844838125f64a24a9c83bb029318cc31a908f2096016c87592d724760524241d31925750eee988908900ae0fa47c890b1216618541d7890524ca1b6c70386011cde393c33082410f02412c855805903a6390a1c0c6871f962c0413484f880af015c021908880af0e0422d8f91216200d4b6d908f0c665b04825807900ae0154955919f0db60fbc70392fb0c060eec0cb91d72a823f2c757824125110eee01a8f9121621b6cb6d908f07de4bec1c0845b0c665b048258e6f066e41e458382411602393a1c0c0352db6423c955919f1f2242c485983bb21120fbc70388810c063f2c2408ea118aa47a41349054861b08fc82542b98bb6175c2428195913a0ae4a178194854f133c9eb41e383d6078c0e6429ba7f6461cb978482850b50140044265ac864fec186425f8c0e0c3212ece07001105360a6830a8403180411c41f7a56654720e2c5592845065e14e82930d9a0a3a0c3c7bf054e061a0aacc21184a28e460d8c2d288630a2089c20b00ee01d40ac81c33109033e105857b02ea05dc03b88f5028e033c28493350f5e5fa4c09808d053a0a5c42290db0f621604175875f2d12189c12f40cf819e15ec3cf8e3102ed033e2bd8197019e19b4339820b0af6604c9ea81130af637ac105807500ee040414e8d050eba097c14b411380ee01d40c5820b02b256140f740cfa50a0cf472e820b03d607dc2bd9415079a01dc0469813250a0cec19e80cf004207c420f973d0f4a19b433980d9050a0884bcd8112819f033c14d408d84160e040c78d6b011a375c0aa81730dee05d41e6833d0f2a0a7433a8d150d961b3495580d882ab375c6b5808d02aa05dc9da808d1ad605540cbd84f02ed05566b581971bae02340f881550416604c0c7815927aa60ac8f681c506ae0a3ca5181f2838b35ac0aa815906b647b46eb829d04ba3ba20cbcdd71ad63e44a88415586be375c046820b1ad61e7c0ba8177302607c41ad8621031e0e045dd8363201e5e8c3a38eff0402055433a829c82ab1d1495586cd04c904bebed84c909662912095c5b117d10236095812f011a0cf40aa81c50ded0236097812b1ad6063c1c0820b1bf2006470684eb011a518c3b1941329461ec2046c381031e3834274820b1ad604ac0978df906b62ed400c84eb011a0d8c0988731032e60acc2e8694832f065c79787070e16528c3d64e0d9ad65d9a398c7af266a4ca40cb408d84160e040c78d6b025604bc6fc81c90112023439897669bf30fb4a8d428b89520a2c2554dd786b6375c586829c9baf0d6c1494d6b86b60a744218d1b00731e4c01c4d41867a518c8e284f500b239cc8518707233e0af2680c1e903da3ada670c3912ecd32de37c8eee8ecf0b5c97d41db8d7a1aa40ed425f8c221b5412f42b185621d9a642c6251c450cce4228333307124d63de882d0b6624d4a0e48618df23832391c4cf161d1c5e38b872310c1305641a83292afd2e8e0638b0f906615c40358ce12a452c36421940696132a8c2648d8a9343087c5488329145524f60f1940e84b70074009825b13f117ce95282c90be6242204bc0970ab20c4240fc52712790b4e16983011b0d198e18a97668beb19f49c2800889331264aec4487880e5d3a16ac05905a90ece3b1966a845704ac0f24073845601cc98d8fe680e708ac94983b304564c9489c8b0d225e458430c84871ef609142048b0f00e5121e11592fa876708ac99291390902458a115c22b262244e2115c3b3090e3f9c1158f7b22c618744df914a876708ac7bd84871fce458c026804b22824324875827322964cdc13090fa84570bb41158f9122c1)) (q (ReplayFast.packedGroup 6 0x1d8c1d988bd148b4e1c50ac08d06dd2806a3189c5028a471419a87630f4628040828a03130e0a0c14b4a039c5e409c8154a018f462714a3189cb26ee38bc4e291c50ec614141a5836f06da17e43f989d984162b824e5d4630c8205148e28335041e39cc0e9828306aa14124e2c1450ec64aea4ccd1cd1765015e7178056930f38bc378987a825304a432c84cd23352606717820b1c7d25ce1e1853e92cb051400b49179c5e2c1a480c0372ef9228e56684d31bf9228628d851d00011d761f4989488cb1d748fa8465240d21be1718c2e90cf53e4149428ba9f21a64145468f8d9653e4767468b80ce5d9a339ce2f2a9d192629080008c5718ac70345fda35e1334525440d9c5e10322f2c6cb0ce66062283c63f28d913761c88fee87c75e944b280b086071df400042878c3a09a44c0959084b31864c3c422f8d0e13e2116d5550c91070e32096c4822f13843d840f58a8a55da079c2d929c1036e17193248157012c06d877b0155036e207973481574d2c4c3406f80de56d47cc8e2f2eba4774171926104360864a4790870c065934a82801304e64974133913706820b1c8e48973119e474c44f8ad721ba0a1c342406f80de56d47cc406f85d24024055975d23ba019c01280db014657dc27280f31f46180400890dd04e6461c025824315ae228c433806f07d20f8c75640db81b64374079c2e9201202ac0cf8e2f05c649842838fa31b0e421c1418305034a1fcc8ec40db85d240240128f1f01565d748ee82e3009618d412192611f462de44eb908704e6045c11640ab8156498484340abab6a02ac89b82e9201200acbae91dd05c63e6406d821b0432180c302964d0026005413382c7068225cc8e491d311a64c7c48b92a1239624049a740db9f320ba478f80ab226e03dc1749009005638bcbae91dd05c657dc300964d1f460b1c37d827301b643746c3830503a60c0c14182f525f23ae40e187f30a0d036e02586350486276411640ab85d240240158ee32eba477417195b5043608647cc86030c0a541426e8013002a443478f90dd05760af4109804b0c6a090c17a8341045e228c450886f11663e8c1c88273230e09642fe868b267e1a3c42b845501e603d422d80ab01c2036c06f81dd0bca23f46608bcc931b149c2889218930f090c4c949798ace5c9221cc0f7090210e24bac40904865f5a007c00f15ed25ce07b89c4920314cc2a29553235923d632d8be2918b436c149489d9422282450a8a192552284a429cd8510a61454291921a881b392444042a99b025b546c0840d055121f602689be8a7b0e6429e4859abea231240cd2c711b225d23dfce6d0d5220ac4c347a5a5261e7e428966a8f031af413c42cf906261ca166c2cf059a0c54a5747738c1651a411d4769806e53c21fdc2f5126d07b60f683fa874318341d045b983d6340220bc5b9082d1d7623991f286ab20641aa455183c215423a3c62b1df10d0e17d834283a701740e943db8ed20f6a3a2c05d153d040e1118103107e560a39ec20919711cc6c4690128dc71e745e444f98c3a13e234ac48123f90dfe1bf954687f7077c1fd43558e1e0d52339c63f1bc915460f885508b171eec2d9858a8cdb5ea4a5884470e5a19c498c457385921dca2acc61108961a6a2a6c3df1e1d152e0eb8d648a13335c25e8a6089d74d2cb9a404180824922065c0cb184113a650180b11d0a2872259c4c709662d8224cc831105636da0bcc06702f1076e41581da890f0b04bd14483816242dc2e38c7a88f7082cc42440781da21f4c474381841e0dfc03a91c510b2518c19998130e0e53840e984e8861b15ecbb342a99eaa10047a64149908637b2095ca69284e296a065ca6101462c7201ecbe517dd001e0c88445091a34f4249803d295900060a490ab26224224859800700023d5c20380cb209604ac88090b10486426c219969a8257032c82593112112052485580011eae101c09590b30c3a3f2c24083af120624349268869090e41e4bae8fa327ee42c2065d1c720aa00040a49767062a120c8598687262242240a490ab00023d5c203812b0c3a3f2c240826900fa4abc06587db033e141a0a4d311211242cc30e909b029211cc18690b10dca0aa41c0905500023d5c23d91c720950aa684d90b3061a42c437282a921224c4484484730292001c24c80011eae11ec82597e7173231cc8474499861a42c415490b32622422484d847300023d5c216847b209648ec98d91cf0a9a152c95d430da13642cc9889089029204ac97e890324fa0aa48489101061a497c7e5908f002256c420d849882574c44844802902550aa600384eb055242c420d863f2e110aa685993112112426c239861d029213ac0008f57133224149328903119a1b9423d904b247627dc17a90550702022c01d931b21420b04944890101e2091415485f726c913ae847909b21664c4484484730c3a05240008f5713322414932890d10d2240c93b8029061a42c4372847b2b02412c12289f720f241541748380861b42cc988908908e618740a480011eae2664486887110d2013401486252202086c7e580e1131a01bc82a928904c20c3223dc04b0c3a1024121977887771084925412b80023d5a032c4810c3a50e2003c47b20aa01940038fca80cb42cc34380011eae4c4484480290db609a4585909a800f42cc988908900023d5c01483bb0db6) (q (ReplayFast.packedGroup 6 0xefe25c8c9d14ae04e4113833d192e2e5447e887b27fa329447d898b0d6a1b2c65584d10cba60f2113c4b9193a04e452b8b95077e157c2678227192e515c18e80c11921089e52b84b9193a04e41df84cf0af2329c2af8845182e030414b8c91078a3294365878519261c941b28367162a089c657478594ae0d6c1ae8b15195e028c659472599222e546468319193a295c0358c930f420a8497d8f6c877f04e4149884509723274bb38f910f5e1ec41df97fb07e51c660a3820b130220a495b44b9852e04e442186750af64c64c2b87b0882319d484e413994ae081c90b8c9714ae12e426484bd194632941c8813908220a5c90b8c97108e1c56984868d883610843478427001104e62088297195a19b4653856702721a3400fc01f1c0e5d9a346d217192e104419b929301b64f1a25cd217192e12e40338ce10972019c65684111066485c64b8b950272157c2bb85ef194e257c05988db04865484648861b8d7e13d225cccad1066186c2af94730971186e90b8c97041e186c65381470d1a1afc0ba468da42e325c107833725f61afca99461ba42e325c09c8cad0ace46147d38585866e4bea25cccad08220a5c4198a570abe15dc2f78f29194e2584652875110f203b406181d92ea64d1a09cccad097204e414b86db082232b44f689ef14ae132425e8ca3194a19b45ca8ca7064e159c646836706ca0d646578b1519264bc42c280a30d85161614b8139082232b452b84c9097a328c652866d172a329c1938567191a0d9c1ac8caf1d06324a25cccb9192d04e66568a570272325c5ca8c17064e32341b3836506b232bc58a8c93044f028c1594139997232b203fc75306f6196c269820710621aec9e8927127a6395c94080251312263c03488db133e24bc09c87851e4a4fbc392871900fe1614346822710ae54dc3e2441194ae104465280c9193a12e46568a57040e2c3c5ca4411995a32742b88c9d195a27b44f78a571066133c103952312be258448c887913161044655865919ae2e5403595df2dd25d1409480e92c9e186c19389af191a240c1b38ecb0e2a32ba66bccd714ad10463658c9d14ae32b4419952312c221e410384cf172a01ac20883c32425335e419952312ce23fc64b9775172932e61948b9489e300842788e1098e7205c4924c5599fe38546fe4c538d524f7a51fca11097a2d722c1c583147d313641f8672985f60143fb4be988b605bc5f294591fee116ca2c8be517d23c341208bef97de11d424090e697df3f5c2398fd297d3116ca2c8be5244a09047864be59102021e042808713892f367ea848121dd2f26753828e822f38bc08b4bbb9c5e391a5d9ce2f1bf1044e717811296df38bc6f44afb9c5e2bea3f4ce2f0fd12d867178eb2812338bc04845499c5e1522281ce2f0a050ade71782b6961738bc6294b079c5e369256cce2f15b11cc6717873095ef38bc81544f79c5e13da371ce2f0dc5070671781c095c338bc72045519c5e154254fce2f2ac529167178c4c940738bc80949519c5e2542500ce2f2cd90426717810893eb38bc76e41b79c5e06da348ce2f0d21276671795788e7f38bc39f49cb9c5e47aa080ce2f02011fce71787f2938b38bc72149259c5e3d3a3c8ce2f0f21226e7178ff0903b38bc72d48179c5e27d2407ce2f1ce116ee71785ba8c8738bc32147b39c5e20723d0ce2f101d1e5e71787b28b3b38bc2ce47019c5e1c02342ce2f0d09199671786648eaf38bc3ab462d9c5e18b22fcce2f0bf1177e71785de8bbb38bc2ee45819c5e160229ace2f0a691ce67178e588e0f38bc93744e19c5e1382261ce2f0985117e717845e879b38bc1e643c79c5e0f1a110ce2f044107d671781f483df38bc0f746cf85065c52324ca0f16b25f945a746459c5e3b920f6ce2f29b21d840f68e5a89c7134cb69440b830a39da1f6ce2f107e1f2c27042859a1a4c94008828487670ecc732889a8767133c44d43b1ab1a5eaa1c0cb6f0b6a17042e38dfa86ab2f8c5ef8be1144e00f410383552ee225845c0898b2f2239b4400840b2b750d562df8bda8567171c1018f9d25824fa20fcc2c300e506d62918648820b31740518b48820700cc49240c1938a518c0608845020606d428283b1020a0a0ca0884f525aa5bf20dac20f108a0514a3191c5066a2054387835514060a04c09857b07010416717820f108a518c19a850507620a0ca0881b52ac5040e71780c1041e21140a29463238a0cd41a48f6903de0ec40e940c1820a27140a29463238a0cd43b181f9011a0acc7b493871cf61b4406093770765030632287f50e725da408186d501821234271849283f338bc4e2814528c6471419a836f06da20f436885d1041607e40f5805d07da205450185f9233e57a21f6ce2f107a1d8c28283b1051a1fdc43586cf0f42205a0fcce2f107a48ac1aa967c820b38bc4e2814528c6471419a8a010e0e5384082857b0f3207e41078ac705020e047b495628703083c8e28ea51a8107e68e28707138a27643ce83350ec602349c38f43053904164e283350ec60414bf996551489041671789c5238a280438394e128c619043cb81f9041e272c499810507da0e0495541f9a38a280438389c503f227661b7836d057a3a943fa89d883f31d8c500879728c619048e287070c4218440fc829c9403271419a87630766280468287ad107a29121d9c9c5066a) (ReplayFast.packedGroup 6 0x1042cf842f1d46115a028c10100a2613c5ac41018202014414e410180a22d5c50784d3040e20dc5ac84310aea15ec5a98101169e032435d80c12ece2cbc033807700ea0dec09f875926064c9c43985ad1252216c4b693ef0f6a161c21a85a916a904062188b5900a20a5c2bd820f108a035c36b80c12ece01dc03a81010a32204c492825b21b514662bd88450f623414310841f0b0257fa218cb59041e21145758a0f040e01445ab883716865cec4128b13169e53e408187610af2324a028cb59141e081c028851908622d3c5758555052203045898b2f018e0894c248b432572133c5a9923d0aca21cc43c92c712c209e43fe85ee886314645ac843115d615560338a0f00d60c345a14431941e12f4028820716b24c0c43992c715d610c40608b2e886310c4507451980a20cf45ac4431aeb20a44589405180a22cfc50784311686133cb69443188622d3cc248b5880a310c45a78b3f16b214640289849168501465ac856500a22d4a28cc431169e2cfc5078b59062a4efc47e896330922d0c267856519462d4a218ca0f097a2cfc5ac8aeb08622d0c2bd80dd16a6146426a94568a330c5418e974b0ec62cba26ac56116a110c606484bd107601ac79498610aca04445a943c7824652321c5c5672e8109365a1824d16862d5c32c877107162d0c5ab8659141e0cc45978aeb0ea601ac45686590ade49021c5ca0f16862d5c268867d2311093650782e116ae09346e98b1e85c3133c103829115d62e8c589424d86ce2d6c4198a0f0ae2548c4b0898b099e1964b4f80b082230c54507838701ba2d0c0288b59099e15c4b694051870e03745a18a0f028e1d842bc94d91072210c3d695e50e0a5bb48f1866f0d8e0f1c0fa979b00a2133c8b640dd967e283c2bb811100ce03745758b2f1e1e1db4b8c83c3083e2d3c26a8d89062a0ca45ab95e516b104462bb8b3f02222d6441c978d0cea494c28b4111967e24c43b88c9b0aee533c3a596e3141e081441a838b11f2267c3b885770f16193464d843081bb283c0a380670a322bac18e84d5169e4c145ac80dd16a103be57580750aee4e7c2ba8b5901de0a4458982390b0a60245978321044a5b8c86740ef8aea2d6403a80770aee4e7c0a3824d04724dacb9b8555193a0cc40889719083e03bc95e80d32bf61dfc17082ad0f2d09365ab857516b22bac0339809165e1e441908b1310320894453824c8f23083c6528b570aea2d645758a0f00ce0c843c893268aeb083c0a3833d260a51fc2ba4ca5941e01d403b80c301921c1c5a7976d07a23f7a3c8cb59041e2bac507807500ee019c2bb82070f222d5cafc93d3169e0f44b8c9737165e230458980d70962461c383976d2b811e462bb8aeb273e0a44a088b130b0a39a45978225219e178c866451995d6146418a832916b260c441c4519941e0814033814709aa2d3c98294b110762d643a5838b11f2267c28c84d30bc62d5c3c5864d26311466b7194568a2f15dc0a3817702e650549958315041e2cfc652945706ee16b45a880ad26fe145c28c856d0f964a54277800116b24ee43c84ca58aee283c0a384bd0dde2d3a64dcb59106a283c102838b11fa258c1e88b4f2dc65a1a498c32915d515be2b78b5090732d5c498896711fe283c41c972c9263051c5079773078624c45a793051686134c64d4931907239ac49888ff2e59328e0a393051686326eacb856b16a1135610280c9097a61a498197170ffa21cc5ac892928ca5dca253c1df23550a6e64d856d0ac2373a0a9cc5901462a8a081c4ad053602545b09345069a129a00bc017193a4e7200bc05902ca058c0a981030262005c1ad84d48207058c0a980590206328c3b5823499470164019816502c6083c65182810201328e019801d1e45040e16e8102993b083c0a28d5e8157090c0554c9792b6258447388792a620d12649c147256e4cc40ba805b255603ba648c9f5208d3236b698c50989b47bcb234c338f56398c3b1945e940307d4bcd8a00982f1f6cc2641c1838202fa4bfd3bb0bad11ae4bf86b088cb11942354509861207ba153c2a70a1130566268742941b5c3c14b44b3896657ea3f8c2db292111462288a0c8fd7490cba046738fe21fac0fa41fb83f619ca5f7ce3d198d17f62fe84cf235d2e56025956c864b0c945ca80c118662dfc18b8b7a851b0a3454f4b9d902e08ea5cacb79183e0c9418e80c118352d1e26987de8a2b05144c041b58a2a361442981b521492c265848af589822bd258ac809107e3cba587c13f06f6257c4ad894910b6596c3704a8d84062e748b68d6d151a3e74608895d03ae525a52bd62f168e369a4f7d77f110127b631085810c211386270867a820f041c79349898bba2b649ae85470b2a07d2497c61f30a64cbc48285f724cd2166016861d2b59215e42c89a890530d1c9c047c597de4892356cec7185a33a43568d128f4318843ce86768f375dec42f4785840a305229dc53b00111cce31293848e4b380c00444b9938a00221e2c01100323c121dfc33b019d0e2601881b90a69093e3cd8b6081a3082c0f8805501a245f2113c6750e26573a09cc13914ae089c18a833d192e08141c484b9193a295c09c8227172a01ac19e8c97062a23f44b1887b27fa32941df824f1956210cc2c84cf16be20ec2b28ca703da2c5439997d319464eec654424f91f222a4035865d049d)))) (q (q (ReplayFast.packedGroup 6 0x1ed61b2931a841b0d9498d87b518120da41ad8bc706ca29bc1068291172e2e3c12989b9146a081c60688190d7e07324dccc0d0b9a24d6603946b126920663de8b8f02fa0644a228c07103223ba3dac7b506d230323dacb8f146a081c5fe85bf0f6925361b48bd32da60da414e8a351372301c5c78bd31076157cbb3806713a225349228bec93a316bc5fe49b986d22f4c1048a35198245b4b6988fd1372157c43d8bed2ece5104033930317e926e62de8bfc933b0c5451a899d17da0e445e9945317f926ae416944c933b0e4414986cd17a62ff44ab8c0d107e26742d78c0706d6561c60a9406933b25345e98291244526661488b9692db17045fe495797fa16fc4a6d16d0cda4d9a498d0db121e4744256466d946a12f45fa84cf17c219b40f3492f830a20ec51a82070fde4d9c9de851f17f9248651a916d26ce133c25e8be117ea1b2c22284a907a2079a489cc09181a2f4c57894311469237e7cd84691f49237610185c70d52314c40097fe8f531c4c415864d1eb21d2c3d448d9812a5e62460c999179522e65588ab685a30e4416840ef884e03ba115c01f0a3a02220d9c0b51c4a082c0d9822b176522b62668a7a861f204c7b4830f05b22bda455c3b50851229e3358c6a914b3afc85490870a3e478244dc0352e5121f637889ec8d672dbca844021976a008443e88a48bf71c147e343eba58e239c03f422f801219047be86db2ece3e347c1847311363d8434391011e7600b42fd822f2b160fa41f586b31efe603c539489b93ee5e5477e8f811efe5504a5e8f3a845f3d840168f8d0bf608ba245c48b2a82002444cd40529a92246a6d887d812607ba42ecabb1d89216e2bd947c90af1e74bd54839803200444ab9539079920bec1d917481bf037c448481992c65492380c0150e011fbe41789b930691ed63548c5310023c1a373d6650d4e1b9a3ccd0bb29851e5e875970d095d1e463cc87ef1c711e2e36b8177094e14d236bc035007e05da369c0350a6919f60a38c930ab502ae20780aa87631e7435983b12fd60fb433e46c58f3a1084359863f0c7a5bda29fc63f0a7d1b063be892e8cc321744d5465785ae27f2324d107221d191e02b8ea28bf301d403b81928b53029405380b08b3f461cb52458789a636ca2c2c0a3112d15be0208e09016115563a196530001143681a91910a1914fe20d95588a331114bd445178aea4ae226acc0f1472583461644b19d524d4a23ac7a30f262802218ca551941101e0fa834b0bf10f86bfc83e0877b0ef43008e8e88031304b8043e7978217ba092ca210da604921c5c1e5252227e2135c207080d09662bc934e8383028c135933b117d049651a8a9b063a29f205fc49112b20102044d06d01124c448334089a0ee02fc7a5861d01121b9483a86db220218949258fc104b621f483440bf81121b9412c4089824a3f0405f904f074e02248809074817f02fc7a590770d0e04947e0803b074e3e4483a8f8725f60b5c20084312a72245c3009289273a074c45c8145257a271483981c1239e10a205fc1251f820f9c01d80290806440483a8975207e128c98d800120ee1a1c45c907305ae072c05f906b17320e2c83497d524750f9e2399076824b0f9c7a58403024a413c83f9076824b0f9c7a5812520ea18948e3821b207e012c17780010c3e26fa1f3c12504b33e4483a4125a0ee096448392cd08ea049482784b107ce471c81f44b184b2241c9668125209e0e9c8e38431a0ce1b942008619207e18d401a84311f825f84482890724ca4b3433081251932087482780010c061dec9d3907124ba271224dce75052510c6833903f0c6a1b9420086190112381c82786290d0e000445c90731c0e18a4000904f0d0e181401a903f0422419c1cb87672a72072cc4d905725b241ac37d80851132065c4e2890b041e365c3838c90811341dc01d906708e61b9404491c7207e0f9c7c392d90c064e9c7288e6087cf3d2c8958974871755f424d892112250d464bf85da85c32b446a2800884bf1334b02425b8c7e61f211bc23711360d44a2f424d8df60b1cb75411183ea16649864101a57a0f9c323825e81df5d9c210800881bb004400c9731286d01fe0c18253312d014640082768083037402880ef00822d4c5078101167e01fca2b84bd169e4efc47c894909be47e4149890f078614fc2858b508203037407780510ee2211c080864d02224c243244247844a548446e88ab048d04460288aeb0202195c329865f01ba0a4458980ef141e01fc0208b530ea22744034824302222cbc09f952110ae237c46c86c50d8225344ce86e1284e32dc702411180ce186a080c0dd05222c4c05e8a0f040e014441980ef15d601fc0208b530ea252a40598b9b168612f45978b4f0662040403380e112661a347fa410180a220cc575804116a603bc03f8751115a1e2a077c04109aa2d4a06ec04116a6014406e80510ee22bacafc8b5700fe01045a987512482268c4b1838b141d03762b18b5080ff283c03f8b3f00a22bac1938b1f06ce0d645ad8b370f7a62045a8407f92620142020c07f167e04440288041168615c403f8b3f16be283a03fca0f0082014412682e11685010606e804101de1afc28b4041941e01443b889d113a62d5c0a3857701de083c57589332dce05ccafc8b2f062a0cdc4608b1f162601fc5a783d101ae12c4ad787070f82) (q (ReplayFast.packedGroup 6 0x3e744ad895d12c24b1c49492bf130621e42ea8b79111250b42a58b83170e4f2c394811d261620043dc932d2b8e075c0c080a101da19b45bb88a727ce2e12453c49f1dc2110c02694a48cdb26a4a5382768a9720b42a594ec8bab2e1c16080b117223e744ae92bf12b6239c4af8949143a080c4ea89d7041e175408a835916fa1ef43619529202e534414f807f0a3e144c8e2870316f61b845c445d5840616b49cb835916f9104650e85d701622e2c0c285ad170e10445c6930109a6259c47f8837040634449c6889316fd10465c385d50bae16b44538b7f22da4d9c267855f0ada19b42088b80914f175c5c380b11716061444988a7099e602c5c09849271e01fa453c0b10bae2e1c5c585ad114e02c45c38893030a080c1b38b79130a4e3c443807f12a6145c20b8b88914f224c0c287f92719224e08e836716f121fe2e393a901464fa242ac32f294109361b6824d06e9213ebd3978e909b5d949c288e490732d2c87446f9904216b436b820b078a52540cf82c107d20b8c0bb893d0e324c4410e870906864e74302955f021632441b2836b1f420b9c044801f22f2213c00285d322ea45ac8b89173219621fc350839d0df20844b51482184160f1436b836508f6021414e480f9042007a29ecdf31891138e6b68aab09c636d21dfd5171db6007a126d37108c108067e88fd91f7a58e47e641cb8d9a27e2072cf3d1e8e3ce479a877d0499021601d80e501760214a12958f263608041b28f87032e180428a823a837f0d9468d40dd81ba52820d9c03b0365049e1b2829281cb55ec98d820106d60b5c1af81bf039600eca9c84a3016a116c1718365033e0b04880864f01323e1c14986010c26180c36682670366157c1df8b45032e27e4033883900f2107406180f107d2049c14993191a362c34663882721b60b9c09282071e5203946a18d7f1afa1ef480b412781123b5409380052196459487e9173224245d443f86870df614f21dfc281102e203a100d31b05c6440401d80bd03ca550405c8e7d077e021442682911f0e4c44300820100124aac4e2820f10a71c1cb44484da202313a40cc6252eba4c442fa43bf8d96154a068c0d1278504c609883be8fab134cc12428789020a1a014c02912e91d9608a8852822f1d7c08b453d842214f2032c02d00c90e863b283a08daf0b8c36b43bd88320ef2384d75d249516e6312937883d7077c2dc409183d602422a4c1f10a911546384855088430bb41778000874b10841d240078b9a001a252c61909491f4613489cc8f9f13246dd406584d20192132c2ad04c917ce29385f28ed705143b54611960e1912048c1df012115260f08548880f36341838406898311145cc440180fe13a474b8bd7080228a21f6c7cf054616b451886cb09821f2c41f94b9089e21542c097ad0c220fb4c3544c18982133c2648d950b7e362a260c7d10b86130455547d1957216fc55747cf8f9e13042678ab30b5e2aba3e7c7cf1b1e16bc6c547cf899216c455245f987223fca29dd3252762083c14886bf25f614ea262c5f900ee3c841ab40cd819a028c5298a831572231c55640cd948630dc6098c63098a01ac0ff9759287603323abc0a3156a1aa455c45a99c42298a1f5c3eb0add14de2d48a4d015228621f5c5a9015228e2106cdd518d101fe106807f181a0fac5e9891310322fb4c498a3487d72e3c106807f1a4630345788a3507d6122e6088f9d03ae547c4ae43eb80fe0834578884d181228d45c780a31a460a445cb80c709162f1cb0983eb110d122e107848b109a302403f8c0d041a2bc451a8b8f014653ac5fa8847099e2f8429b828b26120f4420d87cf19c114de4268c0900fe30341068af1146a2e3c05194eb17ea211c2648bed099e2f841488b970d9620b4691902d180e061470e95191126221c4a987d52d9e1f443ab85371805122e4268c0900fe30341068af1146a2e3c05194eb17ea211c2648bed099e2f8414886cb08be122c46487d58d964c2445387d51b55232634c828b2e664c22245c347041a2134604807f181a2bc451a8b8f014653ac5fa86cb2efe4b64baf884709922fb41488b97105a348c2458c07030a5464449855f026e05ca245c6cb2efe4b6422293f305a2122a426c07f181a08345788b8f2106237240cc20d00fe348c6068af1125e2484603407f971e0834578896d00fd102e05193ef06c74f6ca3d407f80fe30241068af1285628d215ac84d25824d3203fca35056a2fb42648b8f041a2bc42e2916d17a6502446488ef05222e5c063807f08150ad651a820d15e22e3c05182b517ea51ec43c88fb10e603246608bd306ba2f1c1f58998856b2e3c51a82b505222e5c1b18be1099e206460387cb2f7920665c7820d15e2028c101944f10ea4afcb4b43639e8a5ef41b18c0688170d745e3436385222e5c51a820d15e2028c1ae88e9178d0ad651a820d15e22e3c0518bd30526102c9f38c06841b083415a8c09146a206426484cf097a2fb45f08bf529161b2c49a8c0d30d60a4c1b18f45098619c44984935856a302451a881909922fb4106895717a5206615a8c09146a26741068bd3129a3034c49895717d90ad615a820d841a2fb45c7835b06d22f1c60687bd146a123e10384c9281508365c7820d146a420c26784bd18122f845fa86cb06d20a441ad8365181a2e5c5e38a6f04a626e43da848f1269) (ReplayFast.packedGroup 6 0x58e40668ffe86730a5c50689f91aea0ce4229820d2c7232c21fad08b20f60fd4842445388a625f209dc6210e821fa409d4421884215ec92544218af6105e1a187ae878300cc93643a1908a48b218fc6350c664382179c26713f1074e10786bf0f15016e0e9803500f2016c8f880551f2248a4b6090f105e605940b7816b0002469412092fb05820e843158e07052e47847d0860504e60fbcb7f831f2a290e8636d81d32d8243c47c8922905e605bc8d2824102ca000401a807900b647c4703964d010a0fbc01797d72072289c0538b80873f00f4bc58cda85e73e440e996c121e256d417941d3806a08640e9811508410c7e29989f524310bce91483bf0f5e4694156c24100fd074e0e9931123c1074e01a925f2b6a469400083a7006a0fa476f876700e60b0c07b96ff26de48644529341083a15dc0b5920d23e2087430086030c0a559c4fa91fb274e074c88f8def21e104f61db83a1073d04ee3ce92ef0f41026e37987a326f1014663b8a4b055a31f41038561027a3224b10895d12ce260c47f8051188e1ef4c368c512a060bca028c051016231dc5258207055a31f42b0813d191258844ad895312be252404d8ec11ae6023464387510276320418bc5cd27e9014663b8a4b040e0ab463e8561027a3224b10896711fe257c4a0809b1d8235cc4f489e700a23e7c6408c51088a0c5c623942f1112239218bc82d040e2ea4361413d81363b046b982ad027a02c40288c810b961114a5d8d672b921c14ac3405198ee170404d8ec1149612f426482ad18fa1584103818500a2321c0608c3d027e61142c7894512b64dea028c185055a31f426c85c10ac257343a892a91c76257c4ad83c312924b1c4a994f90a82163420b8c1903b20f04028413d81363b046b985fd055a31f463b85611496081c10588fb28820a5c2e88c8129f2035c26c83c30c5a38ec907857b190d026e14e82ad18fa31dc04d80b10ac20d941ad8369185a311ca648c88827713642b085bf236d026e525809b18ce04ec2a58c888137026c644813b949607fc63b82ad18fa17042b085e912ba4afc09d836709da30b209dc2ad18fa1584646409b88b6292c0ff8c77055a31f44f489e70b9215847ce895f12c2259c4a4899f10f223fc7cf8c51063e321c3a8871f2cfe0c5c94381d9027e04ec09e982301da30f4050809b00ce09144998e3310950c7e7ce896711fe3e7c628896110f225744c192bf12be25044a4882d055a31f463b85610b92292c0ff80c1187a2394a13811d0e524f2c985932d2b8e14c43dc81d7014213e41f880ec862f0ab463e8c772906320441685610b92292c0ff87510e3e4a1c2a18541115e19341e184d7188e54aca178485088a31bca7b8f2928ea3172179cc2d06ca239405842ad855a31dc23580b10b820c7c2b78c5111920bcc643856d27410bce060857905e630f418b8c2c8adf0c7c107856f190e15e4489456f855a0d9c61685c11496081cae6895d257e13b6b41835d188d0c7e2e082ad0e961db43b08c3d190e57342b6895f133e0c7c6288367185a0c6c3938cb4863f0c7c464446b99a60ab664482ad0b7e31da156cc77191216a415680b1105a292c10385330ade1edc64395cd0ada1c7c4af895b12ba13b44cf92bf13064f2c2a5811d08d61f9c0d787ff1002200c3dc97c30fba028425247b7828e15d49828c511d8245b2276cc2d062a292c4f489e725e24ea44b38c4711fe590c7cf8c3d18a215d4276456f8b5202c44168a4b040e14cc62e85fd0ad617bc4b388ff1f3e314423588e489db15bc643446b905a081c2f7895d13064afc4af89412796152c08e87290a5a50b4b1e89150f6e1ee4be184ed0c3a11aa156c0b1191223a46288c7712423174156833d066e321cb498c2c924323a462885750aee321c2b6965d003e0cdc61642ad905a292c1038c5d0bfa15ac2f7801f12b615e44738c872d26558461682ad1879244ebb98575067a324a2d4ca4b040e16a418a88c918a20cf41988c87187a558463b45a984165d5c5258207028e05d49a98c770abe15dc03396210bfa258443c80ed01861bdc62394c90b5123ee2df85af1912510464048e98b8e2322156d2bd053e0ab4a948c4691cb27a44f38c2d27520d6462348c989be232463e856118ed232626f88c9190e15b463b48c989be1d8463b856b18ba52c476083768e7720f439d891e8b5343cc616456f86422e3217fc24504860bfa1f5c56f07d616a2453c3930531083675a820c91273b3463d86a718c9040e08194f88f635d543d845d5a62200244aa92a724bd16f699292fb1c3e0022208c4112ff20da420897f90b7a16c45fc8a2d09923cc40c887cb179e20ec14e8293170e20fc36680a703ea1544a0f80c3041607ba208c45b25e906062d68411030217545c185cb143a224c04c8b91170e17545c180b10406133c269980b17022e3422298190d960f445c485612802259c47f8f9f16fe211cbad93091c96341a449cb91170e17545c180b10406287426784d330162e045c6844530320f445c485612802257c4ae896712824afc47f93e91f3e2df45bf8359285e2de4444c4d70a5917562648a1c830316b40c0916d16fd060620880b1040616b450e81810b962e0c2748b871126175407581d7018e46545bb883705222e322eac875257e06ba0c0ca1d082215fc058820313aa275c2d68b91105a))) (q (ReplayFast.packedGroup 6 0x267c1c382db03ee0e1c1bb83a985360e96ba3829286ef1b2cc37967885b70ac469882351b922abc10283f32b3e23f44b188f9133e157cb23967910ba1934aa142b1846a3724557820507e6567c47e896311f2267c41a8be70562371c16d855f0aee591c6e1885d0ea21b2c1d2986a85b7372455782052b3e23f443d838703ee20fc6e48aaf040a567c47c899f2e320a6c6e184df1c0a16b43898f450fed0ac66e488ed19d636e42af9719053508d61c3823517ce04ec9df88fd10f615ec5578205070e07de6dc885d03ee51ec94c8067013216b41f1823faeae48ca11ad849053907de5578db910ba4c0a09dc31d018234c2090d7571e7d047e9c2927f10860ac497b850481e3295c6248a8d06ee2cf204ec281158e2e7202ec23500ba1e5a04dd5b50136211c19b821b04325d7498980112ec6272a04dce03066e4c6c93095b501365d74bdf409bab6a5d74423820f2ec659dc37a86430d8e4ecc2bb84151bda00646ba85ba80f74b2c1b8400d908a1ec2005c587155100160058885000a149c01795a7001a38c4039400b910a0014293802f2b4e0034039811f01e2002c288851d080221a404e807b229a3dd4090809b08a6454412282fb2249026e09d86210f3a19049c286db07d2454c8a292fd08e6241c04d86f110fa4b3439f8681182d04867ba90c508da45448a9861d228a26fc8808fe280f721a401788852b4e1004002851d0a22047c00580f1001a149c039809d068618a4bf585952aee1c1407a87910a8e04840fa92bd0daa4bdcb86813b08d60964382862925ee3a040908e390b96173c259913b1ee65bc403d409d805e455c7bb914f0e0a55dc07a913d07e201c40909129257a08fc4cd90c72732456a006c7f1001901b616d9316801b00bc442811f00160034002851d0a4e21a408a83a700da1d9482397c72d8647dc2bf809d006a497c85490a708ce110c93e890327e2480a04ec115074e1474293802f1f665d9c38482d3214e101421f90ec80db00bc442811f00160014288852710d204543b3806d03ee0e9c04e82d32eba3c2a0fbc5110a4e3ebc0178071080647fa04ed193074e3ebc1228589010101b63b3802f110a047c005800d000a100443888690e2215240368115010a0ea498d406dad8615fc27d85450a4e0e9c0368f471df640ccbe3901b207211bc0fb406d89f61514b61857f0a66149c017846900da027421a97c7091609a432b911a813b0e9c2c486571dbe02741d7890324ee49f42428fbb23e2554c914448584d2110c88943a9a59e0a72036c3a70752029c0368fb52f8e237a234c4fb0a8a149c242945508d2122e29383a723f65f1c9a04485ad8615fc1d384851e8e3bec81997c720364dd40fbc1f708851216240945488d711ac6258f7888d70fc4204913e88a73dd4ac491508803148c00242df8c520b7cb0d43f79fc25cac8a4426b81921aec13542cd859a2bbc1fb8cd318150fde1fb8c05059a2bbc5fd8a330f761004c408bd100fe114c0678131062a2e9c394960688a70b34577808d178a0fdc6028a33040e082cbab8bfb17be00f42b58e17299230043818ba687ef0b345778cd3181610041fb8bd088032fec1668aef0b7e28cc103835b06ca2f145d387bd0e526204a65807f0ad60cf40678bde87ef2fec1668aef19a6302c2df8a3326ce624c8b6856117d600f4adc851918010b361668c0117f6158420083f7174e0d6423543f788022fec1668c010ac2067c5198453181620b4a41872907ee301489384d703361f5c2d3942f1002176c21a844512962fca229c40117f60b3460085610b820d74229440197f60b3460085610b8228cc0ff8bc508022e9cb4187fb257e30144ae85e91786323cadc4401978a2fec1668c010ac228cc4ee89db05821004605836708d510060ff92f1258221fa166ca3303fe2fec2e082cd181610045d3848b090a01fc4e1968512ba2f4495f968306ba2f12242ca3303fe2fec2e082cd1816122c2bc8761090a083c489448b828e2fec519856b0ada2f7c03f93050aea1f1c41e87612ee62fccadc8bd103ea0f0c064883b0d6a3b82200c2cd18162fec200856d00fe0cec39d4401859a302c1b38484859b28cc166840113b607fc4ee92f112ba4afc43f8bc5174e0d64242cbfb08d71704229d36717a110065fd85c1028e15ac2b68bdf00fe4c142ba95b922da2f42166c82d17f617040a38a3303fe0b3403f94d92ee6135c1e183f70ad62f7c9828bf32b7203247708f9d100225744c1950287ef4bc449f852c859b2fec394811d0b8228cc0ff8f1313860c6c4af8bb911ae1db416640fdaeae03f2067d757019d0fd62e3848a87e72f9c1948dc887132fc41948dde86732b34549832914590c2e2b68da685ab060cc0340cd81463182043c031053a021c1fb83f302de1cdc01883e907ee0fcc0b795b72d824c64934812502ca0b5426780cc810f4bec1fb403187e60fdc0b282d5019a021c423803107e60fdc1f4803502d64aac29a821d2612180c6ba82a285ab0c2c8454087ad6e3a7a018c08507d20fdc1f98be5010e00c405c816b233e0b541c48535091a063c0c89345052e034c5068bc8861736fc1fa40cd87e60fdc1f480352d8205bc428876702b605ac70392fb2556467c48b80790a6a3a4c185937323ce180c02a925d032e0d9c1ca835906ca0ce439b9407261235d422980410802) (q (ReplayFast.packedGroup 6 0xf2c6d1829903f637dc2d981a71aae0d7c62a87ee834f16cc6fe8acb040e06240d388fd30d90a661c393e705310ea6669883b2eae2b2c1bb8df72cde026412481b725d60e3606b813886ef37fc56582072a4a259c47f838c8663051c98241fb811a04c4067833d06dd069e4b188f321b225e42af8df107a25ea4ad7843509ae16320b9d7750599039e0ea8173035a039a0b9c36719fe083c5658da300a2028c1ae8d57030605cc6fe833d018234ec1508051059a01ac18c87e325f6045456882b71ed905ce565857107ce3132073cacb06620754107835d1aae2b2c0738ddd01920ddc6fe818306f207fc44b8ef1304604dc2da887510f237dc95f89610f96069cb2394c5022a157c2b38173078a07ec6f8437783060de41b38acb03fe1b442ba8d3b1be2014409f858481cf039c1c28dfc81cf07543b8883306ee37dc3e58519088a039c2d18df1295a252426b856712e50dde56597d312ba4afcb4b8c7683ab07545b48cd306ee07545b497571596133c6d183cb070a37f41ad8d5707520f661b28cfe875337fc3de8acb040e385446a94cb1a76157c64e437783aa2da4bab8acb099202cc2d68cd31bfe16cc6fb966f06ca02dc10c41d59596133c6d183cb070a07542d685e30b8e16d46ff83d91bed07560288acb099e368c1e583851bfa0ea456580a32c26355c26480b3079607fc709969703aa05f46fb87d706ee11146f885ab0ea225e42b393c887534afc4ae888712a62b2c0ff84c9099e0f2c0598da3070a37f4b9289790abe37c41e897a106ee5ea426b88111bed0e16107833d0af6030414b97670e36035c86d8077070906b602881ad01662b2c05185cb1bee387495f895d111621e40c285ad2c6203a41d4855f00ce37f419e9766835b16b40d6818306ba355a0d6cacb0992014405181ff035a58c46b2888b0abe20cc43c8dfd01d20cf434543e780d60b32138c3e706ce083c56580a5033e17142fc831506ba355c0c196b51de2157c06192fb0a0605da09ec27118ed045e059813d07ce171408b8d5706ba45b46c141178b8a2b2c05283e70f96060cb5a8d652a6a157c413883b1066222c6c18dfd10f20cf408b947b1bba113c435437795960f2c267837687cf132456543d99596133c6d184c901660f2c6fe80e70a321114a5689491be25b44ae443a990665f4c09eccd316d1039e6fe883312be24ac56587cb0b9653140738435088a112c6ee83cb01925a1c24e849f0abe15c42b383c30d6a368c6f894cf028e4e7c09e880b1b8227b4217807503f701dc27840e78b9657243e58dfd1066257c56580e72a465a1c6d18ddd0a3252ec2fd958681cf599c0ef85cb2b921f2ca628dfd125623e443b8acb040e157c2b885671b4637c428c8ddd0796032407383c307b2153c25084f10d6a01dc34996e71b060c549df40e78b965724277966703d2077c3e5855b1016206c3fb97b903f6519c24a842f0132019c073427186d22b2c05980a71bfe3b3413888bf12c6081c26489aa86ef14646d14331814631da16dd75726a50ac63fc88010dd9091e9268226846b228484a4227a37e435456b8f92840b1f6c2aa41f7a602258443c820703ee091472b413599a604d409dc7b30f261e549254135af1e1b3491140b397ce02cc6c58135155e01ac09d8d7115ea0a4409c878f10f2258443992c7040e031c3918dc90a2e03046e18d310aca0894a9187fd135104d609a8315027635c40598d8b17ce371c32e84cd155e0a5c035820704d636e4a7c83c328a207b62af81d2826b04ec6b880b31b162f9c557813506620cf46988e911b9104d61028be70166362c557806b026a371c32e8aff1f223e0a09acbe70166362c557806b027635c41488139018e081c3918dc90a2e030409a413b827602cc6c58aaf03da5f046e441ed827608141c38293053a1b345f380b31b162abc0358c6526d220ec5af986126461594061804103da370a09dcbe702760fca102c0b3161107de25f9302826b370c1238d3081672abc0fb8d71040e02cc6e4857b046a372c4168c65040a33941b2835900820f8c0568d4d07ea04d41139608840b0b040fb8d710166372419e857b040908d60fb8d710166372419e857b06ce0816a87976681672abc10381f71ae22f9c3b882350aee370c158836719ca0c9c10296092be202ca102c1f71ae20ac41488204856308d42bb8dc30ea2157c3b881f71ae22abc5f38dcb0562211c04d8c6505b61c5442e42db840e0fd4020836519ca0c9cab742b19b962abc1038dc72c1257c41f389612d5a319211ac77103ee35c455782351b960ac41488dc72c1257c4632889307ea4f7402085ad2eae0d6c4108c9d1a9a339446a8d30856308d40fb8d7117ce0a5c04d82b106ca16f2158cc651b961dc45578041017a0f8c2ed80ad07ea17e4814885d06420a6cb8c8d30846b2f9c0fb8d7106ce33941938771155e081c63282050522371cb0495f10166370cba38db927a6395c9e880670b5a026411f97a4840b0d9c14b809b0b7907de11a83f3070e0ac442e81f70752137a0fbc2b110ba07dc11a8dc9155e08141f9959f11f225241c385e3015a3714105819105265d1ca7c80d71b860f0cb0581ee856307dc11a83f3070e4a64a2b85ad015a37142af829b2eae082c0a397b32cde10340ba41f7870e0a741588d31046a3724557820507e6567c47e887b11f2) (ReplayFast.packedGroup 6 0x2ac121831507225c1206fc22724c241f417d91c32b6a3e4c8e080851ffe471c06f9108844f21448e19169010a1b6c8e0817b044e46c44ac838504c24ab41bd85bc870b02141138959092247048b48fff04d244248e380091f22126c98c8b4105222302113d1c1238645a40428fff044e1afc83e802b04c209a48849345238e09f41a3834d21aa2d148998d9f138a46ea130d16923861afc83e82c90522470419282d722661bec07b826126322d04a118fb684c309cc0428fff24be3e440088b4504c2190411d910905ea234412a422782f647048e19169010a3ffc36d8699052616f4884836504d21a1c11386b106f725ec46686bf05ae41f4899893705ea0bdc79990d4844f021422d8f6312f9037e06f80671f465d74139822724a2095206fc2d322660b1c07b86fb2bb60d0417183911f465d741b7836d050661ac669406f862a01bc88b9209213248343a3821300fa037c87382d310c6452206fc81f120a4994481924d0a4e0e5c012824300962b5c33089932ae6212406380de85570a4c13982e30432004c10d8603262252440bd92612eba0ddc0128099238e5414133834106f60e241c282ab00de1d1c4314389a0fa425c5a59042855700940338099070a0b1c155438580ce44cc80390c307ee3c0c5ca83d686f7482c41c91c2855703dc15588d3119e242c44f822709024a921bbd5b526220b8c9308f931f56524410d8f5104d23eb47b395051ee60ce61638438863b1204a5542e18b023742165d181034508d684a82352386147c83e42b78d4e170c9ee42a588ba022c7fb42998d221242138cd37063a35f20eac339097a0752117c60d088e37320fdc50d011107561c48d78835b542456841a7924e3d820a9d76702a6069c0d68fdd077651243628015076106b6bb381530de61bc43fa86e2834f3864117817380125f4416d4153aece1e7448888572ece1e7431087a10c7a5a04339413b8ec649fa091c13b02460fa43994123a202048a09ec63f0526167c0cb41238de204f40918f9100ad04f631283e92eba20fc27087ed02a6125caa4976707d25d7441f84e102a61fb424b84930f9a4d14aa487cb10261bc441f82e1051e488c09e4153aeba054c7c8800882a70fa41dc413daeca15f40a3813d0c46392cb9c87010ab904f600484912556467c987819d0b3a5e744e2863f2f1104c639a93ec822f51843f940b7886a1baa05ac0e701820cf408b808d019e20dc05a8a4718b2081c14b8b87104a436c63640b5822e0da4bab808d041e039c05a8d59150a1aa410394b50b6616b42e18d552cde02cc0c88099049221b49d181ef071a354205ac33d022e033c1b4975701ce030405a8d271a7e29e410394b50b661aa42d68d392cde02649618bb6816b0cf408b80cf06d25d5c073813117fe28b4a5a85b30b5a0f845fc966f016e02d448b83ac82630cf408b80cf06d25d5c046836501ce030414b813d0262340c5338cd90d5252d410392c30b5a219404c966e82630cf4bab808d06ca0304107831905424bec56882b72245045e073811701820cf41078845142259845998837040e0a5c576813106ce0d745918b3906320a840a988eb12be24742f68b670b5a10ec89141538542235c46d82cb2d421c4c48f8b64826320dc0608b3306f602c45b686a9296a16b4056838102620dcc59c95d70f7a2d943ac867f0d6a1aec5ae80d7088a191437f85a529c6168a098d3f327ea10d43758b5c822f0a5c08b819f067a039c0988c7b106e2ffc5678203285602b41c093e71bc220942108da682630cf4098857b0af203041ae813d06ce039c86d81ad02e6069c0a9931b09b9054e07381530cba4a4c8c441739a4e34d40b98a78835b28b45fb8bdb25462fc20d3c31914ce33bc66c817383fe20dc412413186ce0cf497d9766822f0304073829704e604c408b8341027a1ef40c18f9d11ba5ffc15992e312b625744f189e518721a74351825511ce4afc4c187551166549c35c82a512d504f686d83ca8263039c5c390d711b9045e07381170796134c26683851545045e2e380c1067a21147ce88dd12be25744b08c39188a236c4c1898b06b2309c18c811705624ccc389891f18ea531c16386bf0111045e32e842118b1039e08b80e7034d045e08b8b69159637fc0fd83f518ed039e08b8b6903aa039c0d680b3017a09c208bc1a719a637fc4168acb040e07ec0988dfd06ca33fc08b813d011a16b406085cd1aae17b469d8df712b6239ca6b413199a637fc41681311b462b2c2b8952312ba260c6698dff022e04f42d685cd1bee1eec9a183d8826304c46698dfe82632b2c10381170b5a07ec41685ed12b625744b088e712a6260c43c81311b0604f402885cd1bee0d6c3dd8d57031250643f2941d288a10d4134813928f612b46ee41319596081c08b85ad03f620b42f6896711fe5d5c105838702e637f4098857b302617c44d341739596081c08b85ad03f620b42f6896711fe05ca0fdc1d5034f60a46c14117834e045c6c1813d19a637fc416975706b6355c3de81d51596081c105966f039a37dc0be85b30b2210d49888494834f045c3da8d82822f2b2c103883b034e02cc26481171bee16c42f6896711fe5cb45654117834e02cc0fd8dff022e4b920fdd8931595069e41d97571596334c0d38377075237dc6ee966f01920264a0f41a799a637fc5658207099e))))) (q (q (q (ReplayFast.packedGroup 6 0x2442408ff701a63bdc990862925fe38e434a959b251e0b9a069c023262202447fb80f5003a12040298b0d00fe14dc120908d0f8a00d49ce805905021452048c05300464c4400e825901ea00b4586931904e602441f483af120649cc06991c701e2095487f885122321df403f80dd01bd03c601180d3231603c44288ef681e3008c586931900fe423406ed2fb273a051495d40d380464c4400e825901ea00b4029809107d20ebc482926504ba18a4069920d2316333c87340d380464c4400492fb04ba18a400e825901ea00b4029809107d20ebc4829265120649cc5869319052209cc12a80f11182125c24885ad01a6446466790b881a74bec01a827d268a025406e8fb7024a028c7288b2d01a503c68c682d705da448c19c808881234c4400e86cd30d62c3414886db012206b4078918b033e0a1c87f91c704ba002430180352556467c8f44091a622007412c82730db6102404384b7168a3eac8e3964100cb496412a405380464c4400e8b0d052209cc36d80f524123c340298091231206b404384b71f522d148e3911504d20194035817a81230b8c93082fb04360cfc84b920b05ea4a944819273119a095449b91152a0a451a029d2092622007412c9407104e2c34148827307d22164481927324ee493412a9115238e09f4142829500a60b8c58280910d09014e2af90e507d24c6400491892de210740ad91e50622014c7948124852b00741f48859121226542199201068656d497d920b0efe0b0428d955705ae451a142d1c721ca4c44586827300fe55348f2828508660d0cada877e850b471c366986b280e2c34148841d168a0b8cb128b04838b0b043cc417baece157c88240f98f323eb2069c0d3014643d457340d3a2da2892011c02301a63e44bae82850c4a214416b9311001217d493f8843302d034ebae80231f221752011c27305221c24bae81a50d1a106c1f48625262209743209399238e08740118015002600442af885102f60074af992931f221b6c07a858901a64af40e2877326c627fc9478e35269e49ac50586810fb60ebc48392cd309a4264906898d01f215ca0d2d75d0c4a4c4412e86412732030433d40f587e20aec1ec83c5074e03d474b81a500fe0a543d79263005e3d040b28fc4834b03d481283d905760f140d292fb0d7e0f9c7e2429581ea409414a83d905763a5c7f79021078a01fc36087af2f4e0f2429385211f8a407c9b48988852b0aec7f782c10592389c7e240f585760f141ec90210c324bfca488c99068638c47e282c1002a008c7a081a52dfe4074abb80f50a6640343cd829487e30f641e283a707d258b41e5c4b7010d0f261e283a7203a610c28883c885770b8c1ec9021078a0e9c93094912b6a086c10c8fc5204a3d04b168605002a0f2c43182f505763f821ecd75d1f223d04428902507b240741e294031f8a189410e870904360044aa8900d07e20f9e43182d71fc10f8616495bc87b33fbca018fc505920f1430f8ffb2dfe1dc41f48507304d0f2e1e28527103e19844818fd3119a0b4c49b8fe087934bfc7e243c5a6223ffa10ac3c5169204d46da821522d90f168b685c101cd0ee60c187bd0b9220b42b085eb19ee449c4af895b12ba028c4a488e7257e54a49cb829f0a2647143708c3483471ef40d143b1835a0a721d6c0d7230e024456341adae1605145cf831525764c64312884c81ab1b2c78d84af01aa06b21d4cf291b350e8ebab84b087335d5cb3740e19ea603840e341a5834a40821c6c2d72c490e2649e8718870f034438c438597e212f4516437b899e22b21bbca6d20060142085cdb111050176c278421008500dea7c805c801b036c00683bb00850036021857b0f5e189c01b800d2fd25d6c14e400d8f5e003417887f5201d00de021857b0f5e189c99a97e9094e05dc48080372ee60e8cbc783770b561c14085820f05390dde021857b2fd21ebcbc780cf2ba50cb61e4857d003d0aae293850f2125098640585471405096e85388a109e509661d3885102f5091e6a995ba846b1aac946422796063e744ae92bf0b8e584c13492e2842b16fc07341a79f1a3df40d38f3a841b196432e807e83cb0ddc7a040f7a6220072069d2e101123e0c8c5917721fe3fbc89180270732013407b80d2834b3fbc1228f4081bf43fc88a82451ecd02aeb7896ef1eba09047d4401d803a1afc83e401d83ca3ffc01580ab053a0a5c139801d0e12497c9498f910c4a162412d801306b23e4c89991c1234e085407b8399009a034c884827f04ce538c32340d380fa22dc12a401d81be45a442891c3059202ac14b8273053a0e1c0f28fff005646fc6588617003a3e4c122807f24b60cb445e91a711c648ec123401d90a2470c8df861701be32c48b482c901560a741c9829703ca3ffc0158e0707364bec01a87672382180c302835906ce44cc113815b01a600748cf8421083a49d410694f9200a46e2069c617059209cc06981ef0c1e44241348255016222d40d28995237a218427e91b8844f045411a955f275601fa0f2c0df0156440401d84a30c9e41f498d821d053a0a5c300860506ca0e4cbc981e5017a2f742ef84ad044e245c0ad80631155089e65891c3237e45a47c99767048a591403f82592371037e21e80ab810a3ffc11391c1015609a48848391055502ae11382fb238656d47c9926120fa5d748df80df21aa) (ReplayFast.packedGroup 6 0x129c40e8da88577039c07f81351b6a16fc0468d490f7a2a9c1038365055a5b3466f4209954e081c07f800d01ce2d2410482ab1b520aec66f836706b236d41dc8d48857703fc1668319018234a2155c20f0af20aaa156c20f01fe0034073855f0ac236a4155c7610cf908260738b490b822a9c10380ff1ad220ec10a8a3115424d9c3a4855f0ac223f46d488f302fa337c19182cc82fb003407f94d926da135c39d89b31b6a48e4b678dae81ff0ab40738db301fe2d242b6817d19be0d9c6da871f115e0d646a4417d9b6605f419382cc82fb03fc5a48db301ce05f46da95cd12ba4afc1b3835d19be5b1c6a4417d9b66039c38f80ff169215b41018ef52cba22bcab0874b19be35249c18d2881ff36cc00680e72eae082c55396e11066081c2b680671e5236640be820906d203fc6da95611a5108260738d69245e515c2df85af07da36d4a208dae82fb36cc0be8d2906420b320bec00d2eae082cb7080ff801a082cbab814502ea5b046d0400d81ce0c541c88d69277e082447e8963001a2d2407f8db30ada61c44e1902f1b6a16bc1f68daf28822a8207fc0ff0676337a07fc00d16920c541c88d69277e23dc4c188fd12c60aac09a8db4801b0c541c88d69277e23f444689630412039c0cf85c106c2512cae6855f0ac236cc6d4833b1462208c5508cdf01fe0474b63930b1b5e06bc6a4817d27ea3e5c04c800d1dad0ab6c148d6885572a9c10380e72a0661c43de8db3011a3522152cd3f1a060c6c7004201a00e0aa4b1c8b9283a75c9c8c541cb8dca24e20c5c57b024d057ea9d895a81f303e497d41278cea53ba07dd76310cd03e601181cb02be0d94093807500ee074c0c580f902f6157c2118427083a2714a6d93191a360a4c42a883f121e0d7c7db80fb0b065aacaf582091e2a1c7c8fc8c3b2b4103e609380770416008c0e580f906ca04bc365835f0402109c20f916f1b25080698c829324d2436a093c023039637cc36580f9024e12bc9088200824f008c0e58df301ae049a100c15f03964f34100801f02b6008c6f983650dee2312100c1cb04165d5c0af8365040252547db42018396008c0af8365035a03e42678da11c35074e2bb81d2833b116c0ce41d3aeae01d41c441cb805e057c07c83650582067cbab807500ee062c0e581d308b64c6468d829324d2209c1438197230e24f42af829300ce08040928f29052b29dc138c27106420ca468e428780ee01d40c5827d138a05ea100c02f07d2007c0448423138a09f41008285810a4bb2113d12d07ad074e0e5802f00ee01d40c5820b2eae0fa40af83650582067c0e9815b084610744e28ae10526008c487827d13424bb485a819d040344b4002890d07ad074e0bd802e839700bc213817a837f2a5425e8d7a833b0a944408ff682f75d5c37c415f90863e440df40f986ca0164149828101f2056c01a898081f301641b2829312ca4e7202ac16b2d8200d40178e0700f214d4301805524ba065c423806180464c246f9402f80c23e44b608085005e03e401a8c9902be1eba07cc02f010a5b047c8806101f2057e0b58165006a381c64c8767262214d4301925d1b7a05ec0ce815f1fca457c13490f8833b447481b826900b505ee8298fc904d242ba0afc3e1179a58e207cc0611f2205ec9558085006a4c4435f81d31c4a03e2017cf912d8238c4100815f255600bc142808500c200d4988876703a638949c080f882bf467c95597570066057cb6d853503d60d340ce82912e1e072a100c02f2d821afc0e9893d032d00be71880852d820184143802f00b600d497d876700f24e040398055032e0d941b383590402090417b839f15ca2ef41138bac84033fe485e402f80c25b040428e31050a059498882871f221df414a802f0ece01fc5f48241040240ec1349048852b1d9c03f8be904824004100402f80c20a14164877d2d8238c49888f911f421b6c0178527052a58e495285f3121224144ca92650e5e17dc6658e0b04820fbc25b876721810a565f4807e850f05ac369925d0c06381a142ce311f22213a0fdc4cf0045079609a8a1483970dc406e883f2b0d05ee7c896c12a0103e60d684b7024a0cac05183fe81e312d45984091836a0b9a030c08501e202447c880f90ece00d4b6083c11932018431592fb233e072c04497811f424bb424882c105265bfc431820f06b24494087853481f300d47c884b701224c4403c92c505162c3498c8eed1a660cb2078c09104164c4401a8497037614d2048c09101b9037e28080b281bb0a8c01140d380464c2415140918d96226a037c1fb0165014e15598028047021401140298abe5794707402380521b6c07a802300de014c315801d04b212040308859120e4b3496e849b1c621d9c35f911921ee58e482840618c560fa41e5405380a600a42de8053004600a498c9311052600244238f331132018495d406f80a6008c01480f52316482498885bd05261cdc42383650dea01bc71886cf1dee0ab4873406f803a462c904908d12aa3eac2048e7e80a73e8c014c2910046501c04882e300520b4c8e38b14805303d40119311003a09cc02980912b6a498417d82e3043601bc2408291161a0cfc0a286cd30d64c6436d831301a600a40f280f881a73d74204907f071a42e2037c01d04b21b6c7d5840900de48848e390e68123008c988801d0d9a61ac586829101ea)) (q (ReplayFast.packedGroup 6 0x2de409182032da6307c10a835d00a2581432e950b04d6257c26a83c3184a22a4b8782230495048e59a82a702464c2217ac13510a220f496d8b1d0b5a16d43fb87cb19b9094e051825285cb3a6c1b382930d9a0b9212cc25914710b9e27f84df128d0b961e3986a85a700a440c429b90120a6a15dc0210bc9098640d82608553008c14e4153aeba054a007c61f001d0a8626386e682c75e6c2ac411382c6044a054c0a90ead0a6e40a830e83cb602c50e41cdaeae11ea0ddc07f175e2894b488bd4831f0a8417e40d381a60d7c197818d05360372069c18d031e034c0dd820b03620794563418d855206340c780d30376082c0d881cd158d0aa60c6832f06be0a6e86d8fa2831b0b8c06985cd0ba2063c2d68391062a063401141e581ba073606b8fa2831f0e44046833b026a0dba0c6c2a729e60ecc55f838f0215034ebae82a9053620fc069975d05520a6c41f93092eae082c04281cd072207940c79223067e1b34743818d0afa58fc32585a0831b5d5c105975d05520a6c04281cd031a0e440f29223107e1b349848399047e0aec24a87690f92178215dc9cf2ff90aa61b582a8831f5d5c105818e85530b8c14dd7570722082c1b7818f831e0ba40e6427589a61facc11425989a60142039c073000202241629059207a54bc7a4407384b201cc161882f21a654bc7c74259858e0b244178f6d2a5e42fa129c1850b6a58c2122c5b52855039612280e484130b2415441fd8506101a0f0c0bd07d603d20e0ced9136240420c9c537008231a40518ab682db16cca5a416983ae53a201bd23b006d033e0c580ce82671074a7c412d865e0412029c053003903ee181808881bf0df40638894813700840118a2b200a5ed2048c5770e11008609680910042051c2bb83a50dde5d341c8928481231b2c10a986b0526243c20d8708804304b436583d50042024404d976301be05dc56893472f325e7c20a800913ee3b4c0f0820b26c646a411d40df85c6037c04d97630526243c0b696770d961bd4c24833f01f65e541808f2e81f70eb458240df8136008404880db0865026e01080912eba04b40c94091825a56d4048841f250a4d1a048d5b501f204b4c2493192cee5d8c149890f083a106400f84a700ee3264149806724d61d9c1b8938704a2131419581251f6e02440fe85ad0381008636583d5041201dc0108553028203ec04d80df30b6260206fc209004203ec04d88670d96082409980df004103ee365855f025a24f407c93470266037e20c8d0680430824c2486cb13de03ec010829b01f25b72010c20901f61b2c4f78077025a0f5404d816902b20084c2d873913024f642ec897d01bd03ee1de842501f508262af812d02ee036c2af87090865064e346817682675dfc96c412d8412211c41f88090d960f54bab837506e204b4a84813305b2064c5da88d906ad082636594030de9070e104874b098502be24888911ae9015602a8253134a259c53f81c315be09d441987530f0e2b3cb5c95cd14e20d9450d4055953a094c4d28a7f03862b7c02a8aab0ae2539c26f80af2cf636c42d683ed0c9a2b7498494bb1591015656f8a9d106a094c4d2894f14fe070c3a980550abe15dc26f878715aa2b3c28586e080ab2b7c13a8a9d15be20d412989a512ce29fc0e1875309be1e1c00f80552d7229c202ac5ad05ca208402a8a1a84a729fc0e188ff04a64efc54e425391c229fc0e18adf04a629c415d855f05a62aac2bb8ad5159e5ae4a638e0504b2268c50d89632b990b4e41982d315ba0a4451b8a590cbe4f8a169c12903a2080c545835b14350aee13a82ba84a729fc0e18adf066e094c00f82758ada2b3a129c55f06ca286c1ac8a8b03062b7c1018a8b149e23c44658a7f146e0b4c52c8225288a094c400827485a728dc1488add0976436c56242bb8722007a12cc36506b629c41508a8a83872b7c1908a3680ab573456740458c4a19da018c8510f5900a601a821900523e440b78055038600d403c8045005212dc7c8855f07825b0414e836705762fa43158031001a12641698aa105ce4b9c12c42e7801a019c32d83a915510b4e25b96b684b300748f2909721ca09641eb8639079d0aee7c884b7053a0d9c0e1862b00620d520e1c02902d600d429a919f1f2205bcb60805519320874bd3860324ba2812014c035005256d47c8821d2abe543a014c03509ca0f04b60878b0ece3e4425b839327020a740178fb7003e4c64014413b8276070a156c47309490aae1cb93c510b108561c883670a7508261c294ff13221e14b0141b187220cfa0bec46b226a44c41fe8f6e826305148e388290cc904160a280f905b503fe2af835281a3295c8b6400d81fe003407380d1020a35a410a8aa102fa36d441e813516920d842af85611b52051caca83db123e19e4098417d81a204146b493bf11ee260c47e88f3111a258c47c894101fe08545508a31154e039ca29883b001a16fcc28855f0ac236a4bb994d907ba135c1c38b4902fa337c08e8729279606bcaf7852f0d06028c05084f8820b2a9c10380ff001a039c15682ab057636a45a485c1041236d4c2883b912ba352495f835919be04140d8420981ce0aec5a485c1001a03fc1558da9154e03441ae83671a9203040828cdf1a52584ca0696a081a303fc00680e704125d5c09a8db50b7e0aec6b4821515424d9c2af856101a2) (q (ReplayFast.packedGroup 6 0x84011821f0122018c213801f0f9e22e2031c085008e380c07c80bf00ce018c048802301ba023c01082910862085442386f50d924d840979689083a06d47f68fcf1fd6126c6f78fda836b157c0518aad1572231cb2e8a8306b2298a048ce03004603740478021052210c45158847010a60c4048821f12aa1bd49b0812f236a246c19082250936437a06ec1b501f21cf4042804701ba380c05f8187011e0084011818b1342087cacf88fd12c6573442e41b5811e5d9c010802303162684080c08f0e4a380c0108023008e15dc303885d085a19c43358851280641bc76886f30de21c342ee91c70d3503760118047010a380c231408f808e023c5cc80dc811f00a439240478456011c047409385ca3332047c12f0045011e01193110456394c96880470026006404780931932087492f86012632040401486b3138a5a24998885d0b2606d2080c2e326220404004404784564b441718e5304224c44b4784550c12180c30687d3043a381caf9825d0022005436b82390476157c148823110a207fc9c283e90c9a0b8c160931105ae4af4261874b004602145158a91043e26843c2800f1fee4bb40448f37008d08c6301821d00224c44171825d1c0e040606e842d05ae0402115c21100421b2c11582e32eba086c10c986b0c06004c22b80d305a108ae01080290d9608449889767001200dc03c822b263259dcc35829329f208ccaac823102a60dc2118d4f9006e01e4132821b0432180c0098457033608c4935422b83fe0b4a108d31125161a6401082910052084413d80088423008436582e32eba61ac069837483ff190492f8625002611d20fac22b00c503b62b680b2818b031407641e581a603e20e5d4ff070a28fc4c88f190f0a1d44c1f8df481e31cf41d9810b29e65af453a961d01e106ee03f81bb0ada4d9a0dec4152476002204ac095085906aea798cdb06520eca0d3c08f01b105a64288168833b034c0a982490745054e06982da829f1d1440b850904790536a7e8a9a8203040491d40958aee181a031c14d001e45cc04a90fd003a00d40148f91043a086464c91710c2645d43728063010a03e40ce80210e6e0a147f4959103ca5aac097897b0ca6125c2489273085609548b5827305260854bf84063803a45cc7c891710dca00d410e86010432025487e802907d2014414e829725da0e4c1cd87672a720d6404e8bdd25b24e0486d90cb22ce11742ef808300c6459204ac01d006a00a40d38fe922e6126c70392fb1f22326413f827d0c0645c48ba86e5029e014414e8153012a0d9c1cd8491015202fa0a7cff7263203e4bc78021052261ac0a7821f025e2a44020877b014634949b3414f8c0618042488eed012a053c6ba89c52d11069eb45802909360a1c97d4153a5da0d64133414d8c56003a083d2d901e9003e00793111ef9003e0078f8c805b0b04713400f8d7e0e9c00788511f1d003e0448f7d001e3cec01683391eda0b5ca82821a801f3df4007845b08fa53947c4400f820e44040074107807602247be84a31f1e4a9448188cd2a72021410e829d263618041c982d7173a0fec7b6400f9efa003c32780890946149c7c7400f9eb63e2c31a800904223df430e8f83262a11cc37281cb07562424327931b132a022489584a300a20b047c7800f0d421c72016cf3b1efa00b47b082690d0e041c7c781531f160ab47c141079e763d847be8e2b1f1205340448107029a3d847be8f3b1c5601f43438269042618749ca89af305a4ac40d3831d1206241c0ff818324e64b340d58255037a221c06386bd1056537c963953b1bce1bec3c0863709a20aaa0a6cf3b1ec21a1c13493951efa149c952982d12061b6c939918f04a9041e389810714e501e603c802909e903ce95e81510eda03cc1a5870f2b322c2c57e40f3a57a05443b681f5051a3a741a4874e80f34114060857d041e24cc01992ab00f214d4a789437029a1c2c07942a79d4203d212bc9bb08fe02ca0fdca9f18e63f0c5634187951e061c15382a8830f07ec158417f818e060c0bf866c80e31a1c03e802500e2212c42f927312d2061c12b42e98d6e6082172c08f17750ac654c82a883f72a3c0fd8d62854f3c5c0108a9882d35d2472f962a814b171405281691ac9094e129829c84bf56ccb0288051a3d094e1298cc504be008a13cd75705d205da135d75701fa078c089823e84bf297c25e84d3199200846684253a8ba008a125c3631cd5088e35a827882475804004406f88f201ba075c851107a561c05940e992c2262c43c895f123201ac32e95df01d2104c158861d090200b43e88c968197157c41e857b026a0b9411180cb05ea048c07596d3163503ae41e82f50246214409a8c2f0b5a1cf42f4916d12c2297c43c80a3253a58c2065c22305ca15ec2af80eb042a2cd41ae813510a220f465d8a6101962c740c196f904a63354ac38cdc81d70b942bd8215166a0d7411181350abe214441e80eb14da281c52e8a1f106e19741018183301a17bcb748a6312b62584400958711ce262c1a28a6b2bbe09a4a8c40eb826a157c10380eb16322b8c593806b2c0a19744b095b310f2262c40080e92bbe09a464b40eb840e04d42af8851107a094c051824b12c221e407480eb00d6075c5d282cd249e561c97a424b90a220f412f85e91a1616b4941422385ca15ec09a855f107a308451c80b112de) (ReplayFast.packedGroup 6 0x49a4021402b80b200e40238085005e4c4424b849100124c6401b802300423b5c2eb838500c211340158433208e01dc03a93ad2a122fbc407402b806e011c042802f2622125c76b80092632016401c97b50922175c2cd802100460e1403f8fa107d2116c36d806300da05940b5841d079a271404081c720de03ec0d3877d005609cc13e828100b60c7c0328e4f0c9101b6004802f0042048a031c05900724c44030802f0042011c0118385006e021424b8ed7062a05bc0b380e12fe90186023802f010a124401b84970bae113422580092632026c0f34059808e02140179311092e124400480370042175c2cd80592eb61b24030812708665a240a5809280c315ec0174059805e00840238023070a00dc0429311092e175c76b871300124c6497797b52d12018c030814500b1018e3a192ef008e00bc0429311092200dc24b85d7089a008401183850e26002498c968900c201646bb832f06220abc3038ccd085901860238085092e01b40238085092e12442cd844b205a08a48e393a70971016602380852622125c2d681bb00fe00dc19592c9177e15b44574043805e008c0108125097a09c201cc02f00124c6442d4009aeba00bc1dd802f0cea193401b8047004600840428491092e0024384855f084e03bca01857710a24d8c01c80590b96164c021405980121c242af802f084e03bc02394030aee21449b180390de21bcc04284970b5a19d43268037004600842eb84f71e8a41bc0e140398de21bcc0238085005e125c24886750cd619c401b80230042075401c80590bae58a47a284c307060c1cbc1806109ee0382030c02f0cea008401181d5006e2274030806327420532031c02f0046008419481bf15024aa454b406180fe288c5174059af36112c1c14043a0de072a004c047010a00bc24b84910cd619c401b8847042a0a4410786990bae1bc422681630b36117c8ed822d06e603bc004916f199900e601786750046008409284bd052900de98880392eba00da01cc047005e00dc04284910042125c2e696290072010c219842d0722082c090815d11225f7402f8196808700bc01b807709c900e6023802f006e0214248802100720164105811302b2224414080d8807300bc0108095086500de01780f92ece00dc2168105037900de07c8172806717341cc402f834a00a403080330086002491d80630b5a00bc01b80472ece3ccc2be829101aa051c0a980391f6e45ec29e40398066011c0308009247600bc06a8f3305225d9c8e39565006e021475583b1004661ac03d803880c30184031c047010a010c24b4061805e018c09680331b42018404383df21d65eec62b8350810f00cc01b802f025a0cb43b68047010a51c486885cb00863b5a031c061006600dc023832d257a46d43b6854d26621304b614061806e018410a883f261206ac011406180660414019802f006e0184031808705221dac16c857d1939021e031803300c2511c01b81ad00664c64043876924d1018e0308033006e098a030c061006600bc01b804702a24af48da876d00c60244a8996c30b2a165c06a80230356211c107828c812300cc8da802f2c865a9c1b84063806646d4023806307be5eec4bf4063806646d43b480851dae544a030c047010a4c4424b40398abe042c07883b319b653ccc1b865f11f223dc228899f13060b2c07f403385c600be023802f031a0e4401b81b100c60c1401986cd19e100ce7d1802f80c600dc0178033108e08541078291046e03cc2be4033852600a4019802f006e1b341ba8851049a045c0304033806e00e40e48160805f018c0178847042a083c148976729e208dc0198c9c805f018c01b976703ca4d84017837506da0c9441f87cd08c2007c175876d18b5018e0148b452eba018a047ca71140e4b8c52e406381a60e4468c837480c300dc0d880292622361c0044037806e0e440308b45006e018403182912ece1e4c09d94050036261c031803705225014337866906ca0d6408f979b07262542031c03705220184421931100122144619406190863e440178060806f00dc9a44039808e07940ce40378de21c247c887a7168a4c44334866f291a5e6c3c98d150f4e0f1c0428f91006e011c01c87d9261e0064be88af880731e4c4218047010a0a6201bc8430d964c24334866f006e0884bcd803900c6219c01b803910864c24334866f0d960884bcd89d9276a210cb9c801129b2291201cc8670d96210c0239309010a124422396ed0bba00dc9da93450f4e155c09e4037810a210c02393091f2219bc33486cb01220f1ca4680392f36023c2488009088e1a3c01b87d90a7e3932047c08f0123210c023930910a219bcc48809f088e0aea047c843261219a433786cb291a5e6c01c9403078e21447c897390022247c5688a45095d018e3809738808f018c06d80970abe023c02395b50122211c1498023086612b41514097808e021404b8e0312b1024603183910121025e03182fb012e018c1c8818705261b3418a82e3202a093204bc0630722061c18a90152eae018c069808503c609ac1cc857715f602cc70182fb08ed024668d808faeba018e0428023008e018c988846280c7023c010802301ba28ac1488847008e018c048821f0642246c10781310baa0514042807700ea3c0444c86f50ce2025a048c18b011d018e047818b00c60404bb34063811e)))) (q (q (ReplayFast.packedGroup 6 0x29a42b0800714ba0c5ca17811f09f64bc4816800912ba094435488bb04d9001e0028a6b020203749f385bf14a2076c51c4005822e000c537857f0b6e03741988a690ac2520c08f80cf011a0c5419e833505cd000e269811702021dc4533856d000e29ac2d78003074e0ed40028a710f76594c0418a690ea213644d685290fc2250c37289a31379020e06e811702020f44117872d2d3100160ac80dd14ce047cae6895b12a604cc21a81648007134c041800302b229c2001c0030106134c53387712eae0812001c153086a020c0cf84d3000e29ac533856d01fe042c08089c9138e20c43b8815b2f9a1d0c53887bb2ca6059c37286df0d521a8c34e80051dce402c491874d0005001608a8b0125fa001448641678f7616bc8f087e10a2226dc479858a82b7054c04184d314ce001c53585af02021dc4244800902b21d0c53886a91e59054e0b280dc8107134c533800714d616bc2b680ff01ba042c08b811f2b9a080c4af895b12924b1c4a98133086a12b452886bd2f5229a43a884d91c7615041e181d90952088c0418276826706142d780dd022e48fc2c68a6909ae0f44496400789a6299c06e8117020220c43b88445000e12342e685cb023e29c4ae6895f12ba267c4c197a9026629a2003c11701ba040422286d907a615b43b883a7076e0ed4bb680071a7a10dcb33811f0b5a135c53895cd2ca6257c4a08528827b4f9c01541338ea227ecb2985630dca1e0a05cca5d138228e2057c2ef05c101de3f8909e8053005c01440358cbe059a00bce3100ee3e44ada8075015e00d405e81c107c6005c2744035815e56d403a80771f22008c0158035043a181497d83bf0f5e18ac0338ac3041e0d9c8b7883307823b2425387071922039c05c86a9159e2db42e980a3028102e652393e11e5231b203bc07700ea56d47c887af00fe005e0118f912b6a18ac03a8067002e0f040fa825b04824102057c07502f64bea03bc0752b6a3e443d78c7900464bec0bd813d159a2dac1fa83671c0101d6015841d29f2381c301842300ea01dc24892fb092e18140ad857702d6559c3e08ccd2c6e116203bc03502b605ac2ef80af017101d603a80e1026600aa03ac2a900ea0d9c97d407588462f94213857b00ee01d40a980af0bb5054e07a81cd12fa064c05684e900824814903865b015201420a2d7572f6103f607e805a8283039c6f09429159d03f6538942919f1034606686a9001903360668a57169a2aac0b9800c819b2aac103800d09a603342af960512be236c0ba85791b5a02346a580d106ca03046718d2d2d420c645f140d1819a157c0a940cd82ea2aac00680d1028a019c07e95d1264e327c0648d9d019a023486d40cd95560514033800d01fa223c0668b4c81fb295c0bb85ad028a05d4555800d09a605bc07e81b300ba05040a1978508ca36520bbc14500ce03446968175001a20dc55584d3062a0cf419d8a571ada338c04693bf1652063c6a54145828a05dc13c8a5682ef05142d6823f14ad05160ba8aab001a134c0a28315067a3e120a2caab040e0034269977112c221e44ae92bf2ed605dc5a6811503523182068c175155600342698145066a05bc0c380d11ad9061e3b188511a0905d66db81750616061a0bacdb71a5a05d46db8aab001a134c1038be30cb60c2c12f4187955600342698db7040e061c47a825e830f2aac00684d31b6e591c4b388ff17c60c9cbba8ce31ada31840c58187169a00a44ff418b86ca295a0c3caab285600320bac32117c505cea158c6082df082cbab817482cf08340ae4165895a00aa082c105054d00260048258808b0024022400d8012003202ec00900b9058e00483768017002400540b5801202d2073c00901cd057600482cc82b300246694155801214920a9c00909c5054600488a680a30024028414d80120dea054c0090151052e0048a0c82930024356414780120d5209ec009114504ee00485b8826300242fe412f80125c22096c0091909049e0048154824b0024766412380121e32090c0092c45047e0048d2a822f002459a4113801234ba085c0091b2104160048a308203002435740ff801215a207cc009178100f6004803c81e70024b3a40f1801219e2077c0092cc103860048ac081bb0024ae240db80120a2206cc0090c7503560048ffc81a7002474f40af80120e6a04fc0090879026e0048aa0812f0024593409580122a1a049c009197d02460048b3a810f00246ae4085801233d203dc0091ab501b60048a6c80cb002450b406380122b6a030c00915b9017e0048d1680b70024689405980122dca023c00916e1010e0048ce8807300246a7403780123582017c0091a1500ae00482968047002414e4021881e18d402584eb0ccd00260048021107e085468d402180460e440178023052217549888047005e002401188470dea1b1c01080850056077c0f480ae8057008c023802f010a124400488470dea1b241488021041e01d40d389c510a5008e0178023006e011c0429311092e3b5c00493192f6a12442eb844d005601b40b2815b199a1d9c775402b805e008c01b8047010a4c4424b80090922175c2cd844d2cee00840b78685085a017c06c827d2221008e01b8047010a00bc98884971dae002498c97b50056008421984292d1201d47468601029200e4437802f0046008400f8dd915a500e60049319062a) (q (ReplayFast.packedGroup 6 0x46408d851f238a145c6ed8a5b0256287c0279196804b001c51c83410b82010c00f80090d7a080c001977112c2262c43c895b258e257c4a08837000e39e498380c70faa57444d491992a7a623c109933d00fa1a1c01286350c2a22c471492650cce15ac020811913c219b2020c5c1271a14ac1ce817e80630024001916d04a5007e101800900061704bb8896711fe00c400f93bf04a5007e018804314de001c4228069041e145c19e80c11852158400f857b0206049a018c009106e000c0038041062a080c00480030b825dc44b388ff00d200c403682530106094c00485c124f5020e7cf8a7080db0c54018804314de080c00480030b825dc44ad8953000e28e4618851718522de493c81f718564f9c6124031808629bc101800900061704bb8895b12a6001c41e80cb10a200c4c48806d06ba30ac614938b183901b6101800900061704bb8896711fe33041294069800e303a02dc0690189010e021845b0ada080c00480030b825dc44b0898b000e28e44f089df16f2196c5a382cf2e8a1ae435b871f0e2d010e00488370006001c020ca39014a308a019c7530642196c920400f92be2524a1383c3095612a40618815161d002602880078012067c007800311ba001c5388373285616b478e85b51a1e4fd49f98cf9086a102a003c023072a010c003804100460d740038a5d001e000c004819f192a0ad2003c02b00860024007942b0b8a17040758a6f0f96008c1ca85ad0fee1c4c01980070abe5d1432d93e71741001e0218009001e50ac2e285c101d629bc05180330006067c01183912ece019c62680070332041a003cf97000d010e019802306ba003c41b80030012016c52e8a6b03061f0cbe995e312b610d44739445095a2942019c023001e000c00483910066010c35d805b14d6287c2da96170c9a196c53780cb082d016ea1585c119f9010e532824519e500ce00480330146010a019c0330087299401183950012003c35d8997008300c45314033801e0024a1585c10066258443c947b19dd00ce004800f285617142e080eb00465d042af83912ece33bc9e8801701e5003e0048203033e008c0368163001e037404283f528f6016c43a835d257e024c9f485c101cd003e0118391001e00be0149766801f00240cf81630abe00cc09e802f030a18bcb19800e806700240cf816300da008c080804307ea5be402d818306ba024a007c05b019629ba004c0230012003c036809706d20d6c02d80930f7a123c021802b27ce00ac007806d0046025c1b4805b06b6024c004802f0b660624019855f30a2256c4a9947727f100ce0078023012e00ac1ad80092eae327486d400f804600cc0078a0706d229c2007c0330046020c1b48bab0066008c041835b06d2330c007808d0132008c1c883690066002401593e719da000c0078393019e0104537865b04690266011800f0066020c1b4835b198600ac41b80030012343c0c487c3013233b40a48ce7014e09bc922859104a2019c21a86ff2eae13d204cd31b016d023600180cd013215942b88d090a2e29ba041d31b0046003c041803316560d7458c8b2511862c4404687c3031220dc0018009016f12b407b84350892111c1d385910b5a4f0204cc0e92c09023600181e0810700cc595800303c2008c1ca80308067000c00780090fb61aa49ad8033296a16b40418b2506e64fd478e4083806652d43ed800900460e4c01588650083035c2d68191073207bc1248eb08067000c00786a90046281c1ad8a5d0f7a3c1c533400f8012008c1c8820700da281c001836906b629c405c8a5d0d52294406b8a1f001e607c4da898b0fbe577c53780cf14c1003e53885ad1592170c1cc8a63049206da004c02301ba00240368a65140e1aec1b4835b14e229743de87bf0b7e299a004c0dd040e00240078097164220dc35d80c90996010401985ad0b96314c5954033812e1aec10388370192132c0208023072a00c459583730d5202dc9f9403190a2561a007c02306d2003c0188cf9299a33ba018c00f106e008c1ad839106d2081c06e83950d7603242658083013200cc6768149197a39b4a1f8f110f7a262c2af8807000e1d2c0184083801e008c1c88369040e03749ac947b27a221b407e968d10e621ec326855f1252263c9f784352c962eac99a927114dd003e0c8802306b60da410380dd0126021402d87bd2816010c2e6800f0b7e039a007c82d019253a404c81448013081c06e80230012003c1b4808301260214017805b0f7a0624064882d2a4a16cc9ad895b29d209a4a7a4083810633e40b68cf28107037435d808d131e020c7368d0e811b20dc103896310ca17b2041c0c90d7620dc10380dd11de263c73697510dda27c44f98cc30d4a1a7c1bc81890f86507448e897104d21bf431880fd0496225c2ff87750a720be43ad400f80460374103800907260e441b9809716422c9458c88370d7606243e1837915c6003c4c789710dda49c43a5864d0f3e29ba007c0c9012e20dc103896310f607742f79303026e157c0bc400986b60d7404b8b25243a2caa003c0ed14dd001600b800e8007134c533800314de045c0028a7110a220f4065816902020374ac385d1106e29ac08f8007066229a2003c56126f6257c4a498450da2296a002c00514d6045c0018a6f020203742228007260a07c49db40078202001453580dd088a) (ReplayFast.packedGroup 6 0x1114949969c8033000c012801b25264c9400082c520c240f482c92b51e91003e004831506ba0d6455e80030af615dc00880750d7e13d4007801b25260004162906120be03ec690400f800610ec1c0932500ee039c152803f296a0062004c391001e002200cc31b14f1002600483671c4e00241b3932501c64a4c1078841004a01d45688171028600ac14788151395003e00c802a801315dc00880750abe15ec07c800f0012016403080e7006e028c16a400980ea15dc2bd800f01f2002400e8adf15162b3c0c1938f022a13d402a401d8abe516c051827503ae007400c980702710076c038140801300442af8a1b16ea0024103801915e612ec5b1400f8022157c00786a9003a00e40778b39142227041038139303600645ae4039a99a16fc5048a1914260de43de871f0ea2179a00ec6a9040650cca4f83f9150a1c7c544400f81ce16fc00e92f112ba260c007806303460252007d2f112ba4afc10180a307ea152cb4b81af27d2044c01c8087022a01ec22284f5001e017a00ec091008e01943de98808013002450d401587220012008c35b06ca038c1b2800306b60e44008801d0056006499286bf0436086430186050026005415e803b25d260cc070403b803600041628fbf209a09a4831401faf023fdca86401d86ca5242008c0110055002e005802a80330094b0c401180760094021838b102a2034aa0800b009612b4abd91010052272a005c0230722002c00f80350ee20b4c0128011230e034c02b9209231200a498888510d7e0574355801d003201bc100401184fa0e4c1ca800b0ee20b4c00f80292622214435f936302e213d4383814300e200f41ac834f00060044321807c807b4c44005877105a6093c3ae80132735007e0348023004a020c8c3803d06ce0d9400f403d8046027c01e8083010a01a4005877100f22ec2042d18b03a6034484080f48107008c034800b0ee23d940a3403d807a01a6011839100161dc4169802500d2461c04d805680d3008c014800b0ee20b4c0348f6501a100d63b880348017008c35f800a80db0d64001400b80da0174005404180065e8caac807c801721441c88025001601041ac802924be036401580f10026099c34b4041a526002a00dc2c903f100661048b92801700a40368391108a1eac3af83a12f4e002c015801106b21d7400c801b2ad60094301821705e500460148003043200441f2804122f501b6036802280fb3b0c8bd82c302f901c616b83472a8901b61c8800b00da1334267806280db01fc169802500af00a4055400b8016015c09a802306ca4a4c038405780160094011802b00ae21441b3839100525d9c9888f650f4a1afc10c9187002a026c13080530169015e0148023004a4c4404f806d2526497c88080d9025e015c009863f06b2052c987810480e3027c036400b85a600a4005802500fe027c055406f85ae000a036c02901a201a40688029001a009401597670abe289cba0820712ba606c45d8bd9230e09441364069804a3d7c91b403f81ce073c566401f9cfe007a012c069004a1a240369795004a00fa036c02500da00fe01f8b9901c100fe034802501ea00a49888851013e1afc0e9802300565d9c4ac83950726157c01f905b00060d9c1b28359017e028c0548ab9293e2a0a036c27b0516408c0f5829302a2036c1ca814f06fd01a6011820f1f0e18040158023263600ec988802500d202740dc8e7c80d312341b280bc804b012c012403f85020b5c08481fc804b008c1ca8023005200942388d86804b008c1b3839306ca00a40129311092e175c2cd859903f50096428802b0506009438481ff02750096036802b05020a0c0119311005201a401f8219043a0b8c300860307261afc1ca836706b20b5c012807100de399c0f78b9d06120442038d3d9021e16740f78309173901be23b83e3024a039c12b80b300de40c41068070804b22f45ce8e67021e009201fc03f002a004c008806d00d200ac1418023262200a41c883952ece1cc427a8d87124a0d9cb3180ad08ee0f8c092903080e30394208406d811600ec05d40698052008c35f836509ea361a025cbdd00871ed4011404188823b0a018c3592635009623b80b480430cdc001401f95d205745ec8be3233a289a004cb1728b60162003c7510ac659fa001c003000e309a001c009000e008451c930112ce23fc0018253064a5b5a001c00716f200840048a39260225744c1895f1292246400f80b1000605641ad8c31183a1ef4c40933314de0cf406080cf0a2e306c610896f185215ac32e84130a1e1b82010c5bf003e001c05881591861007e0048003000e080c2e0977112b64b1c0218a6f003e09cc35e80310042032c42883331472489c4d440218b82007c004820300065dc441b802523322eac00f85c100120094ae88043040620dc001977123321af44b0898b311e39e44ad92c7135218d4714953d10f21f549838a6f006221141be895f1282001c02086351c521854025821311ce157c20780210f5201c41ce852e80831704ae8806704065dc44b088790faa02844c588372a7a256c96393070d0e01f410986bd12be25044b38041022a068406f8137009f083c19e8170804b00942e0804314de007c01882030012000cbb8895d13064afc4ad88e7258e257c4a4819f000e2724538808f14ba060c3de952705664e5cad19333053e))) (q (ReplayFast.packedGroup 5 0x14169807524be04ec06a8045072a004c015863d16c10016011801d0f261e8c014925f01b204b40098b610055000e01780230076157c0289311000600640038a1d149e2934520865b008e15dc51d8a4906421cac00291a1054245c402686a322fd001e00c855f00a2081c269974112be267c0238007001a15dc0088c8b002b00cc620401180a25d044b0898b12be267c4a484d3002a0adc008802700665d1438f8c38804f30fc63f8c6918e21b8409e8c82802b0144ba089611316134c00a820710f2016c4af88db129220dc32d8651007227ac61f8c7f0b7e04fc37094270eb20bfc26d8f291dde1a74174400380464c440148051108a009c50e857b0006290405a8851007a19743d585510101009e0118845262200a402884d3000602d4428803d0f56154402940078046014441b855f004a2e4403f8577170e009c5c4871f0b7e001c3bb82470dba00c40368b7c808f008c014861a803f0b0400f404185820102001c2ed000500ae01586970005010e16082be807f0b040f9403da59e000a01dc367000500e6b0f8050806f039c0588c7918ea0484101876e806b057403f8b8701622e2450e8727040646ca018c15f0bdd009600c800b1701007e7138088803b0e44210400d819a00340058c5f024629040128c588033008c1f4800b0032007400f80510162080c094401f862a00a4bb38019003e0c9c001803500520c541f4857d00620b7495e4035803e00a427a803180320c840a6803507d20b4c00598651475007e0148315041e0fa400f96e0804f057450e8b91170e009638f9744803f007400c803507d20b4c005801f00060d9c1788b9109062e1c0c08ef2803f0fa400c80350052198c0ab855f072a057418a801d00160b0415f829b03022874ba287130e421fdc5c8401d8032008c00e83e9001604c401a82d300523ea200ed75706b60fa4005805100ce13d400e806b147a28ec0e8800305c6058200ed75707d2002c0288a1d040e04a418a8160803300641f4800b2799006601583e9001601441f4800b003a01fc0058a4d106e006441283c329f231c200ec20714990066035950a802b195435186e880231aec92b400f80460026007857b001200c4008807507d20e441ac835d002a000c55e86bf00320d1c9499325003a116c6b7401d811220bc8818027004a089c4868869003a139c869401d811220bc1638527217e090c0394019a5d25e040aa93251a0e007a007c20f001215dc008835d072a003c2eb819b0032055c6a3801d205a24ec13e8ad920310076aba80198022002418a835d001e176c22d85d706b22af4107807509ea2b440b881430032043415c81950c16) (q (ReplayFast.packedGroup 3 0x545c8400f80460074003400d802e5d9a003c02300a2000c098809f000a0064012812318be081c19381ed04bd0016011820f00ba145c0988003005a00a475e804915a2008c05a802d108a5e9c32280528003008c3ed800307260e4400080290ef23af44bb8049005a5d9c30284f502e207142a48043234641bc01c400180460e44014830d0046000c75e8391082e008c060813100063af43bc802907220e541c987db0abe00b4027936315a202d43948001193218a416f80af090e004c020946f1dfe53246214001804602d401697a7000200fc308801b1f29000e01180210006002c007802e8007000c38480230006) (ReplayFast.packedGroup 2 0x9f004600040018009005d000e0058001813e00bc0118007143a01440018001149e0da40588005149a0c9c32d8789148d00162bd8004800f027c003800d0046003c003800100a2000c2af802d00ea15dc27a8043003e5d044af899f00220da40588035023a00da008c0511916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36873 : (runProg 6 (evenMask 217) (s36873,get4 s36873 0) p36873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h72 h76 h82 h84 h86 h88 h94 h104 h106 h118
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3238 63),Z6995,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4721,(R Z7824 u104 104),(R u15 Z761 15)⟩,⟨Z1830,(R Z5300 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2525 113),(R Z5852 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3417,Z7132,(R u1 Z212 1)⟩,⟨(R u88 Z1161 88),(R Z4838 u72 72),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1943,(R Z5409 u86 86),Z1943,Z1943⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7429,(R u65 Z434 65)⟩,⟨Z1369,(R Z5079 u86 86),Z1369,Z1369⟩,⟨Z2137,(R Z5570 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3817,Z7663,(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5198 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2300,(R Z5732 u106 106),Z2300,Z2300⟩,⟨Z3091,Z6821,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3260 127),(R Z7019 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z4771 u72 72) u84 84),(R Z7848 u118 118),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1858,(R Z5330 u86 86),Z1858,Z1858⟩,⟨(R u113 Z2569 113),Z5984,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z258,Z3501,Z7160,Z258⟩,⟨Z1236,(R Z4860 u72 72),Z1236,Z1236⟩,⟨(R Z2002 u47 47),Z5473,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2762,Z6332,Z2762,Z2762⟩⟩,⟨⟨(R Z481 u12 12),Z3665,Z7568,(R Z481 u12 12)⟩,⟨Z1403,Z5107,Z1403,Z1403⟩,⟨Z2153,Z5606,Z2153,Z2153⟩,⟨Z2978,Z6676,Z2978,Z2978⟩⟩,⟨⟨Z676,Z3861,(R Z7685 u118 118),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5226 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2340,(R Z5769 u106 106),Z2340,Z2340⟩,⟨Z3113,(R Z6854 u118 118),Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3294 127),Z7058,(R u65 Z70 65)⟩,⟨Z979,(R (R Z4789 u72 72) u86 86),Z979,Z979⟩,⟨Z1894,(R Z5351 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2624 113),Z6064,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3536,Z7323,(R (R Z299 u72 72) u86 86)⟩,⟨Z1288,(R Z4880 u72 72),Z1288,Z1288⟩,⟨(R u48 Z2041 48),Z5530,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u63 Z2821 63),Z6460,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3710,Z7604,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨(R Z2212 u47 47),Z5654,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3013,(R Z6724 u104 104),Z3013,Z3013⟩⟩,⟨⟨Z712,Z3884,(R (R Z7752 u104 104) u118 118),Z712⟩,⟨(R Z1763 u106 106),(R Z5249 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u48 Z2361 48),Z5794,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3138 63),Z6889,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,Z7104,(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4816 u72 72),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1927,(R Z5381 u86 86),Z1927,Z1927⟩,⟨Z2668,Z6140,Z2668,Z2668⟩⟩,⟨⟨Z366,Z3579,Z7369,Z366⟩,⟨Z1324,(R (R Z5057 u84 84) u86 86),Z1324,Z1324⟩,⟨Z2095,Z5549,Z2095,Z2095⟩,⟨Z2865,Z6560,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z604 76),Z3761,Z7631,(R u76 Z604 76)⟩,⟨(R u94 Z1533 94),Z5169,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 Z2243 48),Z5706,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3050 127),Z6781,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4259 u86 86),(R Z7768 u118 118),(R u79 Z743 79)⟩,⟨Z1813,(R Z5275 u84 84),Z1813,Z1813⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z6964 u104 104),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3248 127),(R Z6999 u118 118),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4756 u72 72),(R (R Z7830 u104 104) u118 118),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1834,(R Z5310 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2530 113),Z5872,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,Z7136,(R u65 Z226 65)⟩,⟨Z1168,(R Z4847 u72 72),Z1168,Z1168⟩,⟨Z1959,(R Z5416 u86 86),Z1959,Z1959⟩,⟨(R u49 Z2712 49),Z6274,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R Z7446 u104 104),(R u65 Z446 65)⟩,⟨Z1387,(R Z5083 u86 86),Z1387,Z1387⟩,⟨Z2141,Z5576,Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R Z6632 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3828,(R Z7670 u104 104),(R u15 Z634 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5202 u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2312,Z5753,Z2312,Z2312⟩,⟨Z3095,Z6825,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3265 63),Z7027,(R u1 Z39 1)⟩,⟨Z926,(R (R Z4775 u72 72) u84 84),(R Z7852 u118 118),Z926⟩,⟨(R Z1865 u104 104),(R Z5334 u86 86),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6004 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z267,Z3510,(R Z7165 u118 118),Z267⟩,⟨Z1259,(R Z4866 u72 72),Z1259,Z1259⟩,⟨(R Z2024 u104 104),(R Z5489 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2768,Z6348,Z2768,Z2768⟩⟩,⟨⟨(R Z485 u12 12),Z3680,Z7574,(R Z485 u12 12)⟩,⟨Z1412,Z5113,Z1412,Z1412⟩,⟨Z2157,Z5614,Z2157,Z2157⟩,⟨Z2984,Z6692,Z2984,Z2984⟩⟩,⟨⟨Z693,Z3868,Z7736,Z693⟩,⟨Z1723,(R Z5233 u84 84),Z1723,Z1723⟩,⟨Z2345,Z5776,Z2345,Z2345⟩,⟨Z3118,(R Z6866 u104 104),Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R Z7066 u118 118),(R u1 Z90 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4793 u72 72) u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1901,(R Z5363 u86 86),Z1901,Z1901⟩,⟨(R u113 Z2635 113),Z6084,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3542,Z7331,(R u15 Z309 15)⟩,⟨Z1304,(R (R Z4884 u72 72) u106 106),Z1304,Z1304⟩,⟨(R u48 Z2045 48),Z5534,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2837 127),Z6474,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3719,(R (R Z7616 u104 104) u118 118),(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),Z5154,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2219,Z5669,Z2219,Z2219⟩,⟨(R Z3017 u106 106),Z6735,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u94 Z716 94),(R Z3995 u72 72),Z7756,(R u94 Z716 94)⟩,⟨Z1783,(R Z5258 u84 84),Z1783,Z1783⟩,⟨Z2367,(R Z5800 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3152 127),Z6898,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z147,Z3359,Z7109,Z147⟩,⟨Z1086,(R Z4820 u72 72),Z1086,Z1086⟩,⟨Z1931,(R Z5388 u86 86),Z1931,Z1931⟩,⟨Z2678,Z6156,Z2678,Z2678⟩⟩,⟨⟨(R Z376 u24 24),Z3591,(R Z7382 u104 104),(R Z376 u24 24)⟩,⟨(R u82 Z1328 82),(R Z5063 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2107,Z5556,Z2107,Z2107⟩,⟨(R Z2882 u24 24),Z6568,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z608 76),Z3765,(R Z7645 u104 104),(R u76 Z608 76)⟩,⟨(R u94 Z1542 94),(R Z5175 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2250,Z5714,Z2250,Z2250⟩,⟨(R u127 Z3061 127),Z6790,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4303 u86 86),(R Z7781 u104 104),(R u79 Z747 79)⟩,⟨Z1818,(R Z5280 u84 84),Z1818,Z1818⟩,⟨(R u48 (R Z2476 u47 47) 48),Z5831,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3252 127),Z7006,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4761 u72 72) u106 106),Z7836,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1843,(R Z5317 u86 86),Z1843,Z1843⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5918,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,Z7151,(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),(R Z4851 u72 72),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5436 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2738 113),Z6284,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3644,Z7458,(R u65 Z452 65)⟩,⟨Z1392,Z5088,Z1392,Z1392⟩,⟨Z2145,Z5584,Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R (R Z6645 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3832,Z7674,(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5207 u84 84) u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2319 u47 47),Z5758,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3101,Z6839,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3269 63),(R Z7032 u118 118),(R u65 Z62 65)⟩,⟨Z960,(R (R Z4779 u72 72) u84 84),Z960,Z960⟩,⟨(R Z1869 u104 104),(R Z5339 u86 86),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2596 49),Z6020,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z272,Z3519,Z7171,Z272⟩,⟨Z1265,(R Z4870 u72 72),Z1265,Z1265⟩,⟨Z2029,Z5510,Z2029,Z2029⟩,⟨Z2776,(R Z6424 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z497 76),Z3688,Z7588,(R u76 Z497 76)⟩,⟨(R u76 Z1426 76),Z5119,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2162,(R Z5618 u106 106),Z2162,Z2162⟩,⟨Z2990,Z6708,Z2990,Z2990⟩⟩,⟨⟨(R Z697 u30 30),Z3875,(R Z7741 u104 104),(R Z697 u30 30)⟩,⟨Z1736,(R Z5237 u84 84),Z1736,Z1736⟩,⟨(R u48 Z2350 48),Z5781,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3122,Z6874,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,(R Z7075 u104 104),(R u1 Z103 1)⟩,⟨Z1023,(R Z4799 u72 72),Z1023,Z1023⟩,⟨Z1918,(R Z5370 u86 86),Z1918,Z1918⟩,⟨Z2654,Z6100,Z2654,Z2654⟩⟩,⟨⟨(R u79 Z341 79),Z3557,(R Z7341 u118 118),(R u79 Z341 79)⟩,⟨(R u94 Z1315 94),(R Z4891 u72 72),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2049,Z5539,Z2049,Z2049⟩,⟨(R u127 Z2847 127),(R Z6488 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3726,Z7620,(R u79 Z557 79)⟩,⟨(R u94 Z1483 94),(R Z5158 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2231,(R Z5680 u106 106),Z2231,Z2231⟩,⟨(R u63 Z3024 63),(R Z6741 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4153,Z7760,(R u15 Z727 15)⟩,⟨Z1796,(R Z5265 u84 84),Z1796,Z1796⟩,⟨Z2394,Z5808,Z2394,Z2394⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3380,Z7113,(R Z165 u12 12)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4825 u72 72),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z1935,(R Z5395 u86 86),Z1935,Z1935⟩,⟨Z2685,Z6168,Z2685,Z2685⟩⟩,⟨⟨Z406,Z3596,(R Z7397 u118 118),Z406⟩,⟨(R u94 Z1333 94),(R Z5071 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2122,Z5560,Z2122,Z2122⟩,⟨(R u88 Z2892 88),Z6584,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z612 76),Z3774,Z7649,(R u76 Z612 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5190,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u48 Z2259 48),(R Z5718 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z751 79),Z4417,(R Z7796 u118 118),(R u79 Z751 79)⟩,⟨Z1822,(R (R Z5285 u84 84) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2509 49),(R Z5840 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3216 94),Z6977,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3256 127),(R Z7014 u118 118),(R u65 Z24 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4766 u72 72),(R Z7842 u118 118),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1848,(R Z5324 u86 86),Z1848,Z1848⟩,⟨(R u49 Z2544 49),Z5966,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z247,Z3465,(R (R Z7156 u104 104) u118 118),Z247⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4856 u72 72),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z1977,Z5462,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6304,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z466,Z3654,(R Z7473 u104 104),Z466⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨Z2149,Z5598,Z2149,Z2149⟩,⟨Z2969,Z6660,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z659 79),Z3854,(R Z7680 u118 118),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z5765,Z2329,Z2329⟩,⟨Z3109,(R Z6846 u118 118),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3273 63),(R Z7036 u118 118),(R u65 Z66 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4785 u72 72) u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1885,(R (R Z5345 u86 86) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2610 49),Z6038,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3525,(R Z7300 u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1283 u81 81),(R Z4875 u72 72),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2037,Z5521,Z2037,Z2037⟩,⟨(R u63 Z2811 63),(R Z6444 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3701,Z7596,(R u15 Z524 15)⟩,⟨Z1433,(R Z5131 u106 106),Z1433,Z1433⟩,⟨Z2197,(R Z5633 u106 106),Z2197,Z2197⟩,⟨Z3002,Z6718,Z3002,Z3002⟩⟩,⟨⟨Z706,Z3879,(R Z7748 u104 104),Z706⟩,⟨(R Z1759 u106 106),(R Z5244 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2355,(R Z5789 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3126 63),Z6882,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7097,(R u65 Z117 65)⟩,⟨Z1049,(R Z4812 u72 72),Z1049,Z1049⟩,⟨Z1923,(R (R Z5375 u86 86) u106 106),Z1923,Z1923⟩,⟨Z2664,Z6120,Z2664,Z2664⟩⟩,⟨⟨(R Z349 u72 72),Z3572,Z7357,(R Z349 u72 72)⟩,⟨(R u94 Z1320 94),(R Z4897 u72 72),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2084,(R Z5544 u106 106),Z2084,Z2084⟩,⟨Z2855,(R Z6544 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z599 76),Z3756,Z7626,(R u76 Z599 76)⟩,⟨(R u94 Z1527 94),Z5163,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2238,(R Z5692 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6764,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4199 u84 84),(R Z7764 u118 118),(R u15 Z735 15)⟩,⟨Z1800,(R Z5269 u84 84),Z1800,Z1800⟩,⟨(R Z2398 u112 112),(R Z5817 u106 106),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3175,Z6931,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3395,Z7117,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z4831 u72 72) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1939,(R (R Z5401 u86 86) u106 106),Z1939,Z1939⟩,⟨(R Z2696 u84 84),Z6246,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z415 1),Z3616,Z7420,(R u1 Z415 1)⟩,⟨Z1357,(R Z5075 u86 86),Z1357,Z1357⟩,⟨(R Z2131 u106 106),Z5565,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z616 76),Z3799,Z7655,(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5194 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u76 Z2278 76),(R Z5725 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3082,Z6815,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z755 79),Z4613,(R Z7813 u118 118),(R u79 Z755 79)⟩,⟨Z1826,(R (R Z5293 u84 84) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2517 49),(R Z5845 u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3232 63),Z6981,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3240 63),Z6996,(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z4751 u72 72) u84 84),(R Z7826 u104 104),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1831,(R Z5301 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2526 113),Z5860,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3418,Z7133,(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z4840 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1944,(R Z5410 u86 86),Z1944,Z1944⟩,⟨(R u49 Z2705 49),Z6264,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3632,Z7431,(R u65 Z437 65)⟩,⟨Z1375,(R Z5080 u86 86),Z1375,Z1375⟩,⟨Z2138,(R Z5571 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2943 113),Z6620,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3823,(R Z7665 u118 118),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5199 u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2302,(R Z5735 u106 106),Z2302,Z2302⟩,⟨Z3092,(R Z6822 u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3261 127),(R (R Z7020 u104 104) u118 118),Z35⟩,⟨Z917,(R (R Z4772 u72 72) u84 84),(R Z7849 u118 118),Z917⟩,⟨Z1859,(R Z5331 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2570 113),Z5992,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z261,Z3505,Z7162,Z261⟩,⟨Z1238,(R (R Z4861 u72 72) u106 106),Z1238,Z1238⟩,⟨(R Z2003 u47 47),(R Z5474 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2764,Z6336,Z2764,Z2764⟩⟩,⟨⟨(R Z482 u12 12),Z3666,(R Z7571 u104 104),(R Z482 u12 12)⟩,⟨Z1405,(R Z5108 u106 106),Z1405,Z1405⟩,⟨Z2154,Z5608,Z2154,Z2154⟩,⟨Z2979,Z6680,Z2979,Z2979⟩⟩,⟨⟨Z686,Z3863,Z7686,Z686⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5228 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,(R Z5771 u106 106),Z2342,Z2342⟩,⟨Z3114,Z6855,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u127 Z3295 127),(R Z7061 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,(R (R Z4790 u72 72) u86 86),Z980,Z980⟩,⟨Z1896,(R Z5353 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2632 113),Z6068,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3538,(R Z7325 u104 104),Z300⟩,⟨Z1291,(R Z4881 u72 72),Z1291,Z1291⟩,⟨Z2042,Z5531,Z2042,Z2042⟩,⟨(R u63 Z2824 63),Z6464,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3713,Z7611,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1470 u30 30),Z5148,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2214 u47 47),Z5655,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3014 u106 106),Z6725,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u94 Z713 94),Z3885,(R Z7753 u104 104),(R u94 Z713 94)⟩,⟨Z1765,(R (R Z5251 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u48 Z2362 48),(R Z5796 u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R Z7105 u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4817 u72 72),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1928,(R Z5382 u86 86),Z1928,Z1928⟩,⟨Z2669,(R Z6144 u104 104),Z2669,Z2669⟩⟩,⟨⟨Z371,Z3581,(R Z7378 u104 104),Z371⟩,⟨(R u94 (R u82 Z1325 82) 94),(R Z5059 u84 84),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨Z2096,Z5550,Z2096,Z2096⟩,⟨Z2870,(R Z6561 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z605 76),Z3762,(R Z7632 u118 118),(R u76 Z605 76)⟩,⟨(R u94 Z1536 94),Z5171,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2245,Z5708,Z2245,Z2245⟩,⟨(R u127 Z3051 127),Z6783,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4285 u86 86) u106 106),(R Z7777 u104 104),(R u79 Z744 79)⟩,⟨Z1814,(R Z5276 u84 84),Z1814,Z1814⟩,⟨(R u48 Z2465 48),Z5825,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R Z3200 u30 30),Z6965,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3249 127),Z7000,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4757 u72 72),(R Z7831 u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1835,(R Z5311 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2531 113),Z5882,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3455,(R Z7138 u104 104),(R u65 Z227 65)⟩,⟨Z1171,(R Z4848 u72 72),Z1171,Z1171⟩,⟨Z1968,(R Z5417 u86 86),Z1968,Z1968⟩,⟨(R u49 Z2713 49),Z6276,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3639,Z7450,(R u65 Z447 65)⟩,⟨Z1388,(R Z5085 u86 86),Z1388,Z1388⟩,⟨Z2142,Z5578,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z6636 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3829,(R (R Z7671 u104 104) u118 118),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),(R (R Z5203 u84 84) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2316 u47 47),(R Z5754 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3096,Z6826,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3266 63),Z7028,(R u1 Z40 1)⟩,⟨Z939,(R (R Z4776 u72 72) u84 84),Z939,Z939⟩,⟨(R Z1866 u104 104),(R Z5335 u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6008,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z269,Z3512,Z7166,Z269⟩,⟨Z1260,(R Z4867 u72 72),Z1260,Z1260⟩,⟨(R Z2025 u104 104),(R Z5491 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2769,Z6404,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z486 76),Z3683,Z7575,(R u76 Z486 76)⟩,⟨(R Z1415 u12 12),Z5114,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2158,Z5615,Z2158,Z2158⟩,⟨Z2986,(R Z6696 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R Z694 u30 30),Z3871,Z7738,(R Z694 u30 30)⟩,⟨Z1733,(R Z5234 u84 84),Z1733,Z1733⟩,⟨Z2347,Z5777,Z2347,Z2347⟩,⟨Z3119,(R (R Z6867 u104 104) u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7067,(R u1 Z91 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z4796 u72 72) u86 86),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z1905,(R Z5364 u86 86),Z1905,Z1905⟩,⟨(R u113 Z2636 113),Z6088,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3543,Z7333,(R u15 Z315 15)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z4886 u72 72) u106 106),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2046,(R Z5535 u106 106),Z2046,Z2046⟩,⟨(R u127 Z2840 127),Z6476,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3721,(R Z7617 u104 104),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),Z5155,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨Z3018,Z6736,Z3018,Z3018⟩⟩,⟨⟨(R u94 Z717 94),(R Z4009 u72 72),(R Z7757 u118 118),(R u94 Z717 94)⟩,⟨Z1785,(R Z5259 u84 84),Z1785,Z1785⟩,⟨Z2382,(R Z5801 u106 106),Z2382,Z2382⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z160,Z3372,Z7110,Z160⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z4821 u72 72),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z1932,(R Z5389 u86 86),Z1932,Z1932⟩,⟨Z2679,Z6160,Z2679,Z2679⟩⟩,⟨⟨(R Z377 u24 24),Z3593,Z7387,(R Z377 u24 24)⟩,⟨(R u82 Z1329 82),(R Z5064 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2108,Z5557,Z2108,Z2108⟩,⟨(R Z2883 u24 24),Z6572,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z609 76),Z3769,Z7646,(R u76 Z609 76)⟩,⟨(R u94 Z1545 94),(R Z5176 u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u48 Z2253 48),Z5715,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3062 127),Z6792,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4305 u86 86),Z7788,(R u79 Z748 79)⟩,⟨Z1819,(R Z5282 u84 84),Z1819,Z1819⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5835,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u94 Z3210 94),Z6973,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3253 127),Z7008,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4762 u72 72),Z7837,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1844,(R Z5318 u86 86),Z1844,Z1844⟩,⟨Z2541,Z5922,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3462,(R Z7152 u104 104),(R u65 Z238 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R (R Z4852 u72 72) u106 106),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5447 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2739 113),(R Z6288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z455,Z3645,Z7467,Z455⟩,⟨Z1393,Z5093,Z1393,Z1393⟩,⟨Z2146,Z5585,Z2146,Z2146⟩,⟨Z2965,(R (R Z6648 u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z656 79),Z3843,Z7677,(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5213 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2326,Z5759,Z2326,Z2326⟩,⟨Z3105,(R Z6841 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u48 Z3270 48) 63),Z7033,(R u65 Z63 65)⟩,⟨Z961,(R (R Z4781 u72 72) u84 84),Z961,Z961⟩,⟨(R Z1870 u104 104),(R Z5341 u86 86),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2597 49),(R Z6024 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z273,Z3521,(R Z7172 u118 118),Z273⟩,⟨Z1274,(R Z4871 u72 72),Z1274,Z1274⟩,⟨(R u48 Z2032 48),Z5511,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2778,Z6428,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z499 76),Z3690,(R Z7590 u104 104),(R u76 Z499 76)⟩,⟨Z1427,(R Z5120 u106 106),Z1427,Z1427⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z2991,(R Z6712 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z702,Z3876,Z7744,Z702⟩,⟨Z1737,(R Z5238 u84 84),Z1737,Z1737⟩,⟨(R u48 Z2351 48),Z5786,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3123,Z6877,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,Z7079,(R u1 Z104 1)⟩,⟨Z1025,(R Z4804 u72 72),Z1025,Z1025⟩,⟨Z1919,(R Z5371 u86 86),Z1919,Z1919⟩,⟨Z2656,Z6106,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z343 79),Z3560,Z7342,(R u79 Z343 79)⟩,⟨(R u82 Z1316 82),(R Z4892 u72 72),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u48 Z2050 48),Z5540,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2849 127),Z6492,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z593 76),Z3733,(R Z7621 u118 118),(R u76 Z593 76)⟩,⟨Z1490,Z5159,Z1490,Z1490⟩,⟨Z2235,Z5684,Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z6742,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4155,(R Z7761 u118 118),(R u15 Z728 15)⟩,⟨Z1797,(R Z5266 u84 84),Z1797,Z1797⟩,⟨(R (R Z2395 u106 106) u112 112),Z5810,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6925 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3392,Z7114,(R Z167 u12 12)⟩,⟨Z1129,(R Z4827 u72 72),Z1129,Z1129⟩,⟨Z1936,(R Z5396 u86 86),Z1936,Z1936⟩,⟨Z2687,Z6234,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z408 1),Z3613,Z7411,(R u1 Z408 1)⟩,⟨(R u82 Z1334 82),(R Z5072 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2125,Z5561,Z2125,Z2125⟩,⟨(R u88 Z2903 88),Z6588,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z613 76),Z3793,(R Z7650 u118 118),(R u76 Z613 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5191,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2266 u12 12),Z5722,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3073,(R Z6811 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z752 79),Z4419,(R Z7799 u104 104),(R u79 Z752 79)⟩,⟨Z1823,(R Z5289 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2511 49),(R Z5841 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3219 94),Z6978,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3257 127),Z7015,(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4767 u72 72),Z7845,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1852,(R Z5327 u86 86),Z1852,Z1852⟩,⟨(R u49 Z2546 49),Z5968,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z249,Z3467,(R Z7157 u104 104),Z249⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z4857 u72 72),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z1978,Z5464,Z1978,Z1978⟩,⟨(R Z2750 u118 118),Z6312,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z477,Z3656,Z7485,Z477⟩,⟨Z1398,Z5104,Z1398,Z1398⟩,⟨Z2150,Z5599,Z2150,Z2150⟩,⟨Z2972,Z6664,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z660 79),Z3855,Z7681,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2330,Z5766,Z2330,Z2330⟩,⟨Z3110,Z6847,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 (R u48 Z3274 48) 63),Z7053,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4786 u72 72) u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1886,(R Z5346 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2621 113),Z6040,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3528,Z7304,(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1285 u81 81),(R (R Z4876 u72 72) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u48 Z2038 48),Z5522,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3703,(R Z7598 u104 104),(R u15 Z525 15)⟩,⟨(R u76 Z1436 76),Z5135,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2203,(R Z5635 u106 106),Z2203,Z2203⟩,⟨Z3004,Z6719,Z3004,Z3004⟩⟩,⟨⟨(R u94 Z707 94),Z3880,(R Z7749 u104 104),(R u94 Z707 94)⟩,⟨(R Z1760 u106 106),(R Z5245 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2358,Z5790,Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z6883 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R Z7100 u104 104),(R u65 Z118 65)⟩,⟨Z1063,(R Z4813 u72 72),Z1063,Z1063⟩,⟨Z1924,(R Z5376 u86 86),Z1924,Z1924⟩,⟨Z2665,Z6124,Z2665,Z2665⟩⟩,⟨⟨Z354,Z3575,Z7358,Z354⟩,⟨(R u94 Z1321 94),(R Z4901 u72 72),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2086,Z5545,Z2086,Z2086⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z600 76),Z3758,Z7627,(R u76 Z600 76)⟩,⟨(R u94 Z1529 94),Z5164,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2240,Z5695,Z2240,Z2240⟩,⟨Z3042,Z6767,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z738 15),(R Z4241 u84 84),Z7765,(R u15 Z738 15)⟩,⟨Z1808,(R (R Z5270 u84 84) u106 106),Z1808,Z1808⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5818 u106 106),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3177,Z6934,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z194,Z3397,Z7128,Z194⟩,⟨(R u88 Z1156 88),(R Z4835 u72 72),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1940,(R (R Z5402 u86 86) u106 106),Z1940,Z1940⟩,⟨(R Z2697 u84 84),Z6248,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z421 1),Z3617,Z7422,(R u1 Z421 1)⟩,⟨Z1363,(R Z5076 u86 86),Z1363,Z1363⟩,⟨(R Z2133 u106 106),(R Z5566 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6604 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z617 76),Z3810,Z7657,(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5195 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u76 Z2288 76),Z5726,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3085,Z6817,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z757 79),Z4617,(R Z7817 u118 118),(R u79 Z757 79)⟩,⟨Z1827,(R (R Z5295 u84 84) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2518 49),(R Z5846 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6992,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3241 63),Z6997,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z4752 u72 72) u86 86),(R Z7827 u104 104),(R u15 Z766 15)⟩,⟨Z1832,(R Z5304 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2527 113),Z5866,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3420,Z7134,(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R (R Z4842 u72 72) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1955,(R Z5411 u86 86),Z1955,Z1955⟩,⟨(R u49 Z2706 49),(R Z6268 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3633,Z7433,(R u65 Z440 65)⟩,⟨Z1376,(R (R Z5081 u86 86) u106 106),Z1376,Z1376⟩,⟨Z2139,Z5574,Z2139,Z2139⟩,⟨(R u113 Z2946 113),(R Z6624 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3826,(R Z7668 u104 104),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5200 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2303,(R Z5736 u106 106),Z2303,Z2303⟩,⟨Z3093,Z6823,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3263 127),(R Z7021 u104 104),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4773 u72 72) u84 84),Z7850,Z922⟩,⟨Z1860,(R Z5332 u86 86),Z1860,Z1860⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5996,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨Z262,Z3506,Z7163,Z262⟩,⟨Z1248,(R Z4863 u72 72),Z1248,Z1248⟩,⟨Z2015,(R Z5481 u106 106),Z2015,Z2015⟩,⟨Z2766,Z6340,Z2766,Z2766⟩⟩,⟨⟨(R Z483 u12 12),Z3668,Z7572,(R Z483 u12 12)⟩,⟨Z1407,Z5110,Z1407,Z1407⟩,⟨Z2155,Z5609,Z2155,Z2155⟩,⟨Z2980,(R Z6684 u118 118),Z2980,Z2980⟩⟩,⟨⟨Z689,Z3864,(R Z7687 u118 118),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5230 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2343,(R Z5772 u106 106),Z2343,Z2343⟩,⟨Z3115,Z6862,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3297 127),Z7062,Z88⟩,⟨Z990,(R (R Z4791 u72 72) u86 86),Z990,Z990⟩,⟨Z1899,(R (R Z5356 u86 86) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2633 113),(R Z6076 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3539,Z7326,(R u15 Z305 15)⟩,⟨Z1292,(R Z4882 u72 72),Z1292,Z1292⟩,⟨Z2043,Z5532,Z2043,Z2043⟩,⟨(R u63 Z2826 63),(R Z6468 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3716,(R Z7612 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1471 u30 30),Z5149,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2217,Z5661,Z2217,Z2217⟩,⟨(R Z3015 u106 106),Z6728,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u94 Z714 94),Z3886,Z7754,(R u94 Z714 94)⟩,⟨Z1770,(R Z5255 u84 84),Z1770,Z1770⟩,⟨(R u48 Z2363 48),(R Z5797 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3149,(R Z6894 u104 104),Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,Z7106,(R u65 Z130 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4818 u72 72),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1929,(R (R Z5383 u86 86) u106 106),Z1929,Z1929⟩,⟨Z2670,Z6148,Z2670,Z2670⟩⟩,⟨⟨(R Z374 u24 24),Z3585,(R Z7380 u104 104),(R Z374 u24 24)⟩,⟨(R u94 Z1326 94),(R Z5060 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2102,(R Z5552 u106 106),Z2102,Z2102⟩,⟨Z2871,(R Z6564 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z606 76),Z3763,Z7643,(R u76 Z606 76)⟩,⟨(R u94 Z1538 94),(R Z5172 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u48 Z2247 48),Z5709,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3056 127),Z6784,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4287 u86 86) u106 106),(R Z7779 u104 104),(R u79 Z745 79)⟩,⟨Z1815,(R Z5277 u84 84),Z1815,Z1815⟩,⟨(R u48 Z2469 48),Z5826,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R Z3201 u30 30),Z6968,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3250 127),(R Z7002 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4758 u72 72),(R (R Z7832 u104 104) u118 118),(R u79 Z787 79)⟩,⟨Z1837,(R Z5312 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2534 113),Z5890,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,Z7142,(R u65 Z232 65)⟩,⟨Z1174,(R Z4849 u72 72),Z1174,Z1174⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5424 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2717 49),Z6280,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3641,(R Z7451 u118 118),(R u65 Z449 65)⟩,⟨Z1389,(R Z5086 u86 86),Z1389,Z1389⟩,⟨Z2143,Z5579,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R Z6640 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3830,(R Z7672 u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5205 u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2317 u47 47),Z5755,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3097,(R Z6827 u118 118),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 (R u48 Z3267 48) 63),Z7030,(R u1 Z42 1)⟩,⟨Z940,(R (R (R Z4777 u72 72) u84 84) u106 106),Z940,Z940⟩,⟨(R Z1867 u104 104),(R Z5337 u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2594,Z6012,Z2594,Z2594⟩⟩,⟨⟨Z270,Z3515,Z7169,Z270⟩,⟨Z1262,(R Z4868 u72 72),Z1262,Z1262⟩,⟨(R Z2027 u104 104),(R Z5492 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2773,Z6412,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z488 76),Z3684,(R Z7576 u118 118),(R u76 Z488 76)⟩,⟨(R Z1420 u12 12),Z5116,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2159,Z5616,Z2159,Z2159⟩,⟨Z2988,Z6700,Z2988,Z2988⟩⟩,⟨⟨(R Z695 u30 30),Z3873,(R Z7739 u118 118),(R Z695 u30 30)⟩,⟨Z1734,(R Z5235 u84 84),Z1734,Z1734⟩,⟨Z2348,Z5778,Z2348,Z2348⟩,⟨Z3120,(R Z6868 u104 104),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z7069,(R u1 Z92 1)⟩,⟨(R Z995 u24 24),(R (R Z4797 u72 72) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1906,(R Z5365 u86 86),Z1906,Z1906⟩,⟨Z2647,Z6092,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z320 15),Z3553,(R Z7336 u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1313 u18 18) u30 30),(R (R Z4887 u72 72) u106 106),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R u48 Z2047 48),Z5536,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z2841 127),Z6480,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3722,Z7618,(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),Z5156,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2224,(R Z5673 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3019 63),Z6738,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z719,(R Z4125 u86 86),Z7758,Z719⟩,⟨Z1788,(R Z5260 u84 84),Z1788,Z1788⟩,⟨Z2383,Z5804,Z2383,Z2383⟩,⟨(R u127 Z3154 127),Z6919,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3375,(R Z7111 u104 104),(R Z163 u12 12)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z4823 u72 72),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z1933,(R (R Z5390 u86 86) u106 106),Z1933,Z1933⟩,⟨Z2681,(R Z6164 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R Z378 u24 24),Z3594,Z7391,(R Z378 u24 24)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z5066 u84 84) u106 106),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z2109,Z5558,Z2109,Z2109⟩,⟨(R Z2884 u24 24),(R Z6576 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z610 76),Z3771,Z7647,(R u76 Z610 76)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5177 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u48 Z2254 48),Z5716,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3063 127),Z6806,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4341 u106 106),(R Z7794 u118 118),(R u79 Z749 79)⟩,⟨Z1820,(R Z5283 u84 84),Z1820,Z1820⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5836,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u94 Z3213 94),Z6974,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3254 127),(R Z7009 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4763 u72 72),Z7839,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1846,(R Z5319 u86 86),Z1846,Z1846⟩,⟨(R u49 Z2542 49),Z5942,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,(R Z7153 u104 104),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4853 u72 72),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z1975 u118 118),Z5455,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2743 113),Z6290,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z459,Z3647,(R Z7471 u104 104),Z459⟩,⟨Z1394,(R Z5095 u106 106),Z1394,Z1394⟩,⟨Z2147,Z5586,Z2147,Z2147⟩,⟨Z2966,(R Z6652 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z657 79),Z3847,Z7678,(R u79 Z657 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5215 u84 84) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2327,Z5760,Z2327,Z2327⟩,⟨Z3106,Z6842,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 Z3271 63),(R Z7034 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4782 u72 72) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1871,(R Z5342 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6028,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z282,Z3522,Z7295,Z282⟩,⟨Z1280,(R Z4873 u72 72),Z1280,Z1280⟩,⟨(R u48 Z2035 48),(R Z5514 u106 106),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨(R Z510 u106 106),Z3691,Z7594,(R Z510 u106 106)⟩,⟨(R u76 Z1430 76),Z5125,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2191,(R Z5625 u106 106),Z2191,Z2191⟩,⟨Z2992,Z6713,Z2992,Z2992⟩⟩,⟨⟨(R u94 Z703 94),Z3877,(R Z7746 u118 118),(R u94 Z703 94)⟩,⟨Z1750,(R Z5239 u84 84),Z1750,Z1750⟩,⟨(R u48 Z2352 48),Z5787,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,Z7081,(R u65 Z115 65)⟩,⟨Z1046,(R Z4805 u72 72),Z1046,Z1046⟩,⟨Z1920,(R Z5373 u86 86),Z1920,Z1920⟩,⟨Z2660,Z6108,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z344 79),Z3563,(R Z7355 u104 104),(R u79 Z344 79)⟩,⟨Z1318,(R Z4893 u72 72),Z1318,Z1318⟩,⟨Z2053,Z5542,Z2053,Z2053⟩,⟨(R u127 Z2850 127),Z6536,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z594 76),Z3735,Z7622,(R u76 Z594 76)⟩,⟨Z1492,Z5160,Z1492,Z1492⟩,⟨Z2236,(R Z5688 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3031 63),Z6745,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4189 u84 84) u86 86),Z7762,(R u15 Z731 15)⟩,⟨Z1798,(R Z5267 u84 84),Z1798,Z1798⟩,⟨(R (R Z2396 u106 106) u112 112),Z5814,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6929,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3393,Z7115,(R u76 Z176 76)⟩,⟨(R Z1151 u24 24),(R Z4828 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1937,(R (R Z5397 u86 86) u106 106),Z1937,Z1937⟩,⟨Z2690,Z6242,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z411 1),Z3614,Z7413,(R u1 Z411 1)⟩,⟨Z1341,(R Z5073 u86 86),Z1341,Z1341⟩,⟨Z2128,Z5563,Z2128,Z2128⟩,⟨(R (R Z2906 u104 104) u118 118),Z6592,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z614 76),Z3794,Z7651,(R u76 Z614 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5192,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2276,Z5723,Z2276,Z2276⟩,⟨Z3079,Z6812,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z753 79),Z4589,(R (R Z7801 u104 104) u118 118),(R u79 Z753 79)⟩,⟨Z1824,(R Z5290 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2514 49),(R Z5842 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3222 94),Z6979,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3258 127),(R Z7016 u104 104),(R u65 Z28 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R Z4768 u72 72) u84 84) u86 86),(R Z7846 u118 118),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1853,(R Z5328 u86 86),Z1853,Z1853⟩,⟨(R u49 Z2547 49),Z5972,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z250,Z3498,Z7158,Z250⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R Z4858 u72 72),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z1999 u47 47),(R Z5466 u106 106),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2755,Z6316,Z2755,Z2755⟩⟩,⟨⟨Z478,Z3661,Z7487,Z478⟩,⟨Z1399,Z5105,Z1399,Z1399⟩,⟨Z2151,Z5600,Z2151,Z2151⟩,⟨Z2976,(R Z6668 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z669,Z3858,(R Z7683 u118 118),Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5224 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2338,Z5767,Z2338,Z2338⟩,⟨Z3111,(R Z6849 u104 104),Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3291 127),Z7055,(R u65 Z68 65)⟩,⟨(R Z969 u81 81),(R (R Z4787 u72 72) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1892,(R Z5349 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2622 113),Z6052,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3531,Z7306,(R (R Z297 u72 72) u86 86)⟩,⟨(R Z1286 u81 81),(R Z4877 u72 72),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u48 Z2039 48),Z5523,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3704,Z7601,(R u15 Z530 15)⟩,⟨(R u76 Z1439 76),Z5138,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2204,(R Z5636 u106 106),Z2204,Z2204⟩,⟨Z3006,Z6721,Z3006,Z3006⟩⟩,⟨⟨Z708,Z3881,(R Z7750 u104 104),Z708⟩,⟨Z1761,(R Z5246 u84 84),Z1761,Z1761⟩,⟨(R u48 Z2359 48),Z5791,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3128 63),Z6885,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z7101,(R u65 Z126 65)⟩,⟨Z1064,(R Z4814 u72 72),Z1064,Z1064⟩,⟨Z1925,(R Z5379 u86 86),Z1925,Z1925⟩,⟨Z2666,Z6132,Z2666,Z2666⟩⟩,⟨⟨Z360,Z3577,(R Z7360 u118 118),Z360⟩,⟨(R u82 Z1322 82),(R Z4902 u72 72),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2087,Z5546,Z2087,Z2087⟩,⟨Z2860,Z6552,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z601 76),Z3759,Z7629,(R u76 Z601 76)⟩,⟨(R u94 Z1530 94),(R Z5165 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2241,Z5699,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6772 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4243 u84 84),(R Z7766 u118 118),(R (R u15 Z741 15) u47 47)⟩,⟨Z1809,(R Z5272 u84 84),Z1809,Z1809⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5820 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z6959,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3399,(R Z7130 u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z4836 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1941,(R Z5405 u86 86),Z1941,Z1941⟩,⟨(R Z2698 u84 84),Z6254,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z424 1),Z3618,Z7424,(R u1 Z424 1)⟩,⟨Z1364,(R Z5077 u86 86),Z1364,Z1364⟩,⟨(R Z2134 u106 106),(R Z5567 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),Z6608,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z618,Z3813,(R Z7660 u104 104),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5196 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5730,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3086,Z6819,Z3086,Z3086⟩⟩,⟨⟨Z758,Z4637,(R (R Z7821 u104 104) u118 118),Z758⟩,⟨Z1828,(R (R Z5296 u84 84) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2519 49),(R Z5850 u106 106),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3234 63),Z6993,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 (R Z3247 u47 47) 63),Z6998,(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4754 u72 72),(R (R Z7828 u104 104) u118 118),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1833,(R Z5305 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2528 113),Z5868,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,(R Z7135 u118 118),(R u65 Z225 65)⟩,⟨Z1167,(R Z4846 u72 72),Z1167,Z1167⟩,⟨Z1957,(R Z5415 u86 86),Z1957,Z1957⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3635,Z7444,(R u65 Z441 65)⟩,⟨Z1382,(R Z5082 u86 86),Z1382,Z1382⟩,⟨Z2140,Z5575,Z2140,Z2140⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3827,(R Z7669 u104 104),(R u15 Z630 15)⟩,⟨Z1606,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1606,Z1606⟩,⟨Z2305,Z5746,Z2305,Z2305⟩,⟨Z3094,Z6824,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3264,Z7026,(R u1 Z37 1)⟩,⟨Z925,(R (R Z4774 u72 72) u84 84),(R Z7851 u118 118),Z925⟩,⟨Z1864,(R (R Z5333 u86 86) u106 106),Z1864,Z1864⟩,⟨(R u113 Z2575 113),Z6000,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z263,Z3508,Z7164,Z263⟩,⟨Z1254,(R Z4865 u72 72),Z1254,Z1254⟩,⟨Z2016,(R Z5488 u106 106),Z2016,Z2016⟩,⟨Z2767,(R Z6344 u118 118),Z2767,Z2767⟩⟩,⟨⟨Z484,Z3670,Z7573,Z484⟩,⟨Z1409,Z5112,Z1409,Z1409⟩,⟨Z2156,(R Z5610 u106 106),Z2156,Z2156⟩,⟨Z2981,Z6688,Z2981,Z2981⟩⟩,⟨⟨(R Z692 u30 30),Z3866,(R Z7734 u104 104),(R Z692 u30 30)⟩,⟨Z1712,(R Z5232 u84 84),Z1712,Z1712⟩,⟨Z2344,(R Z5773 u106 106),Z2344,Z2344⟩,⟨Z3117,(R Z6864 u104 104),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3299 127),Z7063,(R u1 Z89 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z4792 u72 72) u86 86) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1900,(R Z5360 u86 86),Z1900,Z1900⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3540,Z7328,(R u15 Z308 15)⟩,⟨Z1298,(R (R Z4883 u72 72) u106 106),Z1298,Z1298⟩,⟨(R u48 Z2044 48),Z5533,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z2834 127),Z6472,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3718,(R Z7615 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1478 94),(R Z5150 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2218,Z5663,Z2218,Z2218⟩,⟨(R Z3016 u106 106),Z6730,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z715,(R Z3993 u72 72),Z7755,Z715⟩,⟨Z1782,(R Z5256 u84 84),Z1782,Z1782⟩,⟨(R u48 Z2364 48),(R Z5799 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3151 127),Z6895,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z141,Z3357,Z7108,Z141⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z4819 u72 72) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1930,(R Z5387 u86 86),Z1930,Z1930⟩,⟨Z2671,Z6152,Z2671,Z2671⟩⟩,⟨⟨Z375,Z3589,(R (R Z7381 u104 104) u118 118),Z375⟩,⟨(R u94 Z1327 94),(R Z5062 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2104,Z5554,Z2104,Z2104⟩,⟨Z2880,Z6565,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z607 76),Z3764,Z7644,(R u76 Z607 76)⟩,⟨(R u94 Z1539 94),(R Z5173 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 Z2248 48),(R Z5710 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3057 127),(R Z6786 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4301 u86 86),(R (R Z7780 u104 104) u118 118),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5278 u84 84) u106 106),Z1817,Z1817⟩,⟨(R u48 (R Z2475 u47 47) 48),Z5829,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R Z3203 u30 30),Z6970,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3251 127),Z7004,(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4759 u72 72),Z7833,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1838,(R Z5313 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2537 113),Z5906,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,Z7144,(R u65 Z233 65)⟩,⟨Z1181,(R Z4850 u72 72),Z1181,Z1181⟩,⟨(R Z1972 u104 104),Z5429,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2719 49),Z6282,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3642,Z7452,(R u65 Z450 65)⟩,⟨Z1390,(R Z5087 u86 86),Z1390,Z1390⟩,⟨Z2144,Z5580,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R Z6644 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3831,Z7673,(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R (R Z5206 u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2318 u47 47),Z5756,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,Z6828,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3268 63),Z7031,(R u1 Z44 1)⟩,⟨Z941,(R (R Z4778 u72 72) u84 84),Z941,Z941⟩,⟨Z1868,(R Z5338 u86 86),Z1868,Z1868⟩,⟨(R u49 Z2595 49),Z6016,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z271,Z3517,(R Z7170 u118 118),Z271⟩,⟨Z1264,(R (R Z4869 u72 72) u106 106),Z1264,Z1264⟩,⟨(R Z2028 u104 104),(R Z5493 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2774,Z6416,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z496 76),Z3686,Z7577,(R u76 Z496 76)⟩,⟨(R u76 Z1423 76),Z5118,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2161,Z5617,Z2161,Z2161⟩,⟨Z2989,(R Z6704 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z696 u30 30),Z3874,Z7740,(R Z696 u30 30)⟩,⟨Z1735,(R Z5236 u84 84),Z1735,Z1735⟩,⟨(R u48 Z2349 48),Z5780,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3121,Z6873,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,Z7070,(R u1 Z101 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4798 u72 72) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1911,(R (R Z5366 u86 86) u106 106),Z1911,Z1911⟩,⟨Z2652,(R Z6096 u118 118),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z340 79),Z3555,Z7338,(R u79 Z340 79)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z4888 u72 72) u106 106),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R u48 Z2048 48),Z5537,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2846 127),Z6484,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3724,Z7619,(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),Z5157,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2229,Z5677,Z2229,Z2229⟩,⟨(R u63 Z3023 63),Z6739,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4127 u86 86),Z7759,(R u15 Z726 15)⟩,⟨Z1789,(R (R Z5261 u84 84) u106 106),Z1789,Z1789⟩,⟨Z2384,Z5805,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6920,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z164,Z3378,Z7112,Z164⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4824 u72 72),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1934,(R Z5394 u86 86),Z1934,Z1934⟩,⟨Z2684,Z6166,Z2684,Z2684⟩⟩,⟨⟨(R Z379 u24 24),Z3595,(R Z7395 u118 118),(R Z379 u24 24)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z5070 u84 84),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z2121,(R Z5559 u106 106),Z2121,Z2121⟩,⟨(R Z2885 u24 24),Z6580,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u76 Z611 76),Z3773,Z7648,(R u76 Z611 76)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5186,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2256,Z5717,Z2256,Z2256⟩,⟨Z3068,Z6808,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z750 79),(R Z4343 u106 106),Z7795,(R u79 Z750 79)⟩,⟨Z1821,(R Z5284 u84 84),Z1821,Z1821⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z5838 u106 106),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3215,(R Z6975 u104 104),Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3255 127),Z7012,(R u65 Z23 65)⟩,⟨(R u82 Z910 82),(R Z4765 u72 72),Z7841,(R u82 Z910 82)⟩,⟨Z1847,(R (R Z5320 u86 86) u106 106),Z1847,Z1847⟩,⟨(R u49 Z2543 49),Z5960,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3464,(R Z7155 u104 104),Z244⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z4854 u72 72),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5457 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2744 113),Z6292,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z465,Z3649,(R (R Z7472 u104 104) u118 118),Z465⟩,⟨Z1395,Z5101,Z1395,Z1395⟩,⟨Z2148,Z5595,Z2148,Z2148⟩,⟨Z2968,Z6656,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z658 79),Z3848,Z7679,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5220 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2328,Z5763,Z2328,Z2328⟩,⟨Z3108,Z6845,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 (R u48 Z3272 48) 63),Z7035,(R u65 Z65 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4783 u72 72) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1873,(R Z5343 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2609 49),Z6032,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z291,Z3524,Z7297,Z291⟩,⟨(R Z1282 u81 81),(R Z4874 u72 72),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2036,Z5519,Z2036,Z2036⟩,⟨(R u63 Z2808 63),Z6440,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z512,Z3697,(R Z7595 u118 118),Z512⟩,⟨(R u76 Z1432 76),Z5129,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2193,Z5630,Z2193,Z2193⟩,⟨Z2995,Z6715,Z2995,Z2995⟩⟩,⟨⟨(R u94 Z705 94),Z3878,Z7747,(R u94 Z705 94)⟩,⟨Z1751,(R (R Z5240 u84 84) u106 106),Z1751,Z1751⟩,⟨Z2354,Z5788,Z2354,Z2354⟩,⟨(R u63 Z3125 63),(R Z6881 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z7095,(R u65 Z116 65)⟩,⟨Z1048,(R (R Z4806 u72 72) u106 106),Z1048,Z1048⟩,⟨Z1922,(R Z5374 u86 86),Z1922,Z1922⟩,⟨Z2662,Z6112,Z2662,Z2662⟩⟩,⟨⟨(R u79 Z346 79),Z3566,Z7356,(R u79 Z346 79)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z4895 u72 72),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨Z2083,Z5543,Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z595 76),Z3739,Z7623,(R u76 Z595 76)⟩,⟨Z1499,Z5162,Z1499,Z1499⟩,⟨Z2237,(R Z5690 u106 106),Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z6747,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4191 u84 84) u86 86),Z7763,(R u15 Z732 15)⟩,⟨Z1799,(R Z5268 u84 84),Z1799,Z1799⟩,⟨(R (R Z2397 u106 106) u112 112),Z5816,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6930 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3394,(R Z7116 u118 118),(R u76 Z182 76)⟩,⟨(R Z1153 u24 24),(R Z4829 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1938,(R (R Z5400 u86 86) u106 106),Z1938,Z1938⟩,⟨(R Z2695 u84 84),Z6244,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3615,(R Z7416 u104 104),(R u1 Z414 1)⟩,⟨Z1343,(R Z5074 u86 86),Z1343,Z1343⟩,⟨(R Z2130 u106 106),Z5564,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z6596 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z615 76),Z3797,(R Z7653 u104 104),(R u76 Z615 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5193 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u76 Z2277 76),Z5724,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3080,Z6814,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z754 79),(R Z4593 u106 106),Z7811,(R u79 Z754 79)⟩,⟨Z1825,(R (R Z5292 u84 84) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2515 49),(R Z5844 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u118 118),(R Z6980 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3259 127),(R Z7018 u104 104),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4770 u72 72) u84 84),Z7847,(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1854,(R Z5329 u86 86),Z1854,Z1854⟩,⟨(R u49 Z2549 49),Z5980,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z255,Z3500,Z7159,Z255⟩,⟨Z1235,(R Z4859 u72 72),Z1235,Z1235⟩,⟨(R Z2001 u47 47),Z5472,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2757,Z6328,Z2757,Z2757⟩⟩,⟨⟨(R Z480 u12 12),Z3663,(R Z7488 u118 118),(R Z480 u12 12)⟩,⟨Z1401,Z5106,Z1401,Z1401⟩,⟨Z2152,(R Z5601 u106 106),Z2152,Z2152⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨Z671,Z3860,Z7684,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5225 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2339,(R Z5768 u106 106),Z2339,Z2339⟩,⟨Z3112,Z6853,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u127 Z3292 127),Z7056,(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,(R (R Z4788 u72 72) u86 86),Z978,Z978⟩,⟨Z1893,(R Z5350 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2623 113),Z6056,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3533,Z7320,(R Z298 u86 86)⟩,⟨(R Z1287 u81 81),(R Z4878 u72 72),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2040,Z5529,Z2040,Z2040⟩,⟨(R u63 Z2820 63),Z6456,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3708,Z7602,(R u15 Z531 15)⟩,⟨(R Z1442 u84 84),Z5139,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2210 u47 47),(R Z5637 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3012 u106 106),Z6722,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u94 Z711 94),Z3883,(R Z7751 u104 104),(R u94 Z711 94)⟩,⟨(R Z1762 u106 106),(R Z5247 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u48 Z2360 48),Z5793,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3137 63),Z6888,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,Z7103,(R u65 Z127 65)⟩,⟨Z1065,(R Z4815 u72 72),Z1065,Z1065⟩,⟨Z1926,(R Z5380 u86 86),Z1926,Z1926⟩,⟨Z2667,Z6136,Z2667,Z2667⟩⟩,⟨⟨Z364,Z3578,Z7361,Z364⟩,⟨(R u82 Z1323 82),(R Z4903 u72 72),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2089,Z5548,Z2089,Z2089⟩,⟨Z2862,Z6556,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z602 76),Z3760,(R Z7630 u118 118),(R u76 Z602 76)⟩,⟨(R u94 Z1532 94),Z5166,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R Z6777 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4257 u86 86),Z7767,(R u79 Z742 79)⟩,⟨Z1812,(R Z5274 u84 84),Z1812,Z1812⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,Z6961,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3412,Z7131,(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z4837 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1942,(R Z5406 u86 86),Z1942,Z1942⟩,⟨(R Z2699 u84 84),Z6256,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z426 1),Z3619,(R Z7427 u104 104),(R u1 Z426 1)⟩,⟨Z1366,(R Z5078 u86 86),Z1366,Z1366⟩,⟨Z2135,(R Z5569 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6612,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z619 15),Z3816,Z7662,(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5197 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2295,Z5731,Z2295,Z2295⟩,⟨Z3087,Z6820,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z760 15),(R Z4665 u106 106),(R Z7822 u104 104),(R u15 Z760 15)⟩,⟨Z1829,(R (R Z5297 u84 84) u106 106),Z1829,Z1829⟩,⟨(R u49 Z2524 49),(R Z5851 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),(R Z6994 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36873 ok36873)
