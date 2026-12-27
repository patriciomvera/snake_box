import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974943) (lf 8707691939896383438856) (lf 57349)) (node (lf 1826977) (lf 1008913529116033048) (lf 8117540273311982485564) (lf 1826977)) (node (lf 1876165) (lf 900822190524940316) (lf 1876165) (lf 1876165)) (node (lf 8929278100447367282850) (lf 1044957718492545036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098481635332) (lf 3178773) (lf 7453331359479384997900) (lf 9740061028098481635332)) (node (lf 10994736881380318601226) (lf 1116999921649516590) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1810629) (lf 1135024762163740712) (lf 1810629) (lf 1810629)) (node (lf 16846266603) (lf 860285396771553322) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224996691971768328) (lf 3260741) (lf 1098999263142838292) (lf 1224996691971768328)) (node (lf 7852236821) (lf 1008926174237950042) (lf 7852236821) (lf 7852236821)) (node (lf 134155184308434) (lf 113263120072768) (lf 134155184308434) (lf 134155184308434)) (node (lf 7986896979) (lf 1004418178241675324) (lf 7986896979) (lf 7986896979))) (node (node (lf 101715631349897) (lf 3482023) (lf 8707691962986127622194) (lf 101715631349897)) (node (lf 138001260044443) (lf 1080947480969183256) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 630578720997998600) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 1044957723190165586) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1204363) (lf 1958111) (lf 8707836055084459556872) (lf 1204363)) (node (lf 6509830169) (lf 927848736091652124) (lf 8117540278809540624454) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 1117002669220626460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 105015708942356) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3473695) (lf 9003056020057410568204) (lf 5033287691)) (node (lf 7315365933) (lf 963877535123947578) (lf 7315365933) (lf 7315365933)) (node (lf 13893198023) (lf 1135009369000722476) (lf 13893198023) (lf 13893198023)) (node (lf 13429788191944845590572) (lf 860288695843356722) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3422773267) (lf 3457359) (lf 8560118003799113007142) (lf 3422773267)) (node (lf 135801968418967) (lf 8043465042451602014224) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1117024657037197376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131123) (lf 1004418178778546244) (lf 8121131123) (lf 8121131123))) (node (node (lf 6107389979) (lf 3391869) (lf 8707908135768241799218) (lf 6107389979)) (node (lf 68723570860061) (lf 927851484602286104) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 882780300131205128) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 1098999263142862940) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 565253) (lf 17249050849) (lf 6272640659568023879692) (lf 565253)) (node (lf 1315106069726691332) (lf 13423108136) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 119310502109321) (lf 119852807585832) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 118753631862804) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3457325) (lf 972875381952888852) (lf 24740957921293)) (node (lf 16174669969) (lf 123158389325888) (lf 16174669969) (lf 16174669969)) (node (lf 1974497) (lf 981897974504865836) (lf 1974497) (lf 1974497)) (node (lf 16040943823) (lf 1044940128856637490) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 3391835) (lf 6936804527508742930474) (lf 5838675991)) (node (lf 66524279136281) (lf 981894679593959440) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 1117015866312949856) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521685) (lf 878301992559493136) (lf 7453376419664914595896) (lf 51129505521685)) (node (lf 138551150198940) (lf 9150566928849641881624) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 1062924286098661384) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 8559919828922833928200) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 9002776796880513089548) (lf 10134560903)) (node (lf 3825541159) (lf 117658683621420) (lf 3825541159) (lf 3825541159)) (node (lf 15772278987) (lf 123151745286184) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 1004406082137194534) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301723143) (lf 3391803) (lf 909830483788398612) (lf 5301723143)) (node (lf 1089971177395601554) (lf 136352864952440) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430134419) (lf 963880283634581558) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 972882535221231672) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945346069) (lf 3309923) (lf 7453376411968333201450) (lf 48929945346069)) (node (lf 136351858475160) (lf 8264843990133075312664) (lf 136351858475160) (lf 136351858475160)) (node (lf 67626206978123) (lf 8855446081551400173658) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 1004418179181199434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990895282853224588) (lf 878287699444989976) (lf 8707854095871248138296) (lf 990895282853224588)) (node (lf 565315) (lf 1134992876326158364) (lf 565315) (lf 565315)) (node (lf 942187) (lf 846753702135431180) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 9002758780282980319240) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155655) (lf 2105595) (lf 7453331357280361742344) (lf 155655)) (node (lf 1826971) (lf 1134990677303123992) (lf 8560280145480326545468) (lf 1826971)) (node (lf 56630687948871) (lf 9297996768450533867548) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258181) (lf 1098983321835044876) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3326229) (lf 8707709956493916209164) (lf 110511187435657)) (node (lf 837765199679471754) (lf 963877534855512118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1810573) (lf 1117015860944044072) (lf 1810573) (lf 1810573)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 3211591) (lf 6789167522324991524902) (lf 88520417976457)) (node (lf 31339772796967) (lf 1135026965952036954) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 131954818023488) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 1044938474622804028) (lf 7718199347) (lf 7718199347))) (node (node (lf 828750302635278472) (lf 3277173) (lf 8560136024794692288562) (lf 828750302635278472)) (node (lf 9224227824150619963546) (lf 819738699360550936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846489067610) (lf 122604673466376) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956185305) (lf 990910671653404760) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 8658067577) (lf 9003056017858387312648) (lf 1597587)) (node (lf 10805813401) (lf 1008895937198424092) (lf 9003002010946742485066) (lf 10805813401)) (node (lf 13490512069) (lf 8043744272225569259548) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 105015977410580) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3195173) (lf 1044926379994693652) (lf 9597722763)) (node (lf 1433647) (lf 1080966176089964602) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 123151745286188) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 882810542271004722) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3227987) (lf 8117414160427787976742) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 900805697044971536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1117005970708299854) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250681444) (lf 990899676537126980) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698127515) (lf 3506557) (lf 7969840217733447778360) (lf 14698127515)) (node (lf 35738221912093) (lf 1080973871933161496) (lf 35738221912093) (lf 35738221912093)) (node (lf 2072797) (lf 909832137216704520) (lf 2072797) (lf 2072797)) (node (lf 16980599019) (lf 1099005865245966440) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3162371) (lf 8117315066942334484492) (lf 1105927)) (node (lf 10847144912193109426215) (lf 123156241842216) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15638012041) (lf 138546786959400) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642343) (lf 127556167467028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997286160605194) (lf 3457327) (lf 846777889042399252) (lf 9887652997286160605194)) (node (lf 16107552912) (lf 136350381572160) (lf 16107552912) (lf 16107552912)) (node (lf 15101141137) (lf 1117010363385823276) (lf 15101141137) (lf 15101141137)) (node (lf 16040714415) (lf 1098976173398417458) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893331) (lf 3244381) (lf 7748461266753439596586) (lf 10268893331)) (node (lf 3825541145) (lf 8265069165716397735952) (lf 3825541145) (lf 3825541145)) (node (lf 15101272265) (lf 1135043458961997944) (lf 15101272265) (lf 15101272265)) (node (lf 16712130775) (lf 1004421477447696454) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 109962102702096) (lf 8117477220718175928376) (lf 51131384569869)) (node (lf 516155) (lf 9298167903037351002136) (lf 516155) (lf 516155)) (node (lf 12987084341976450695256) (lf 1099000913752653832) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672121417788) (lf 828737101985120264) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 9002812825677532119052) (lf 13355835527)) (node (lf 57727112241161) (lf 123158389325868) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 113263120072744) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 909818390569893926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 3522875) (lf 1044938474622779412) (lf 11745239183)) (node (lf 3825623061) (lf 981897981551394894) (lf 3825623061) (lf 3825623061)) (node (lf 14832836819) (lf 109963645550650) (lf 14832836819) (lf 14832836819)) (node (lf 16175177961) (lf 1004423675531460664) (lf 16175177961) (lf 16175177961))) (node (node (lf 48929945329673) (lf 3309929) (lf 8707773023381373927466) (lf 48929945329673)) (node (lf 94905178124558541550665770) (lf 83567179005976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104575551798932480008470554) (lf 122604673818632) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943288) (lf 1004423676739420234) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778273) (lf 107212584615960) (lf 9003074058645175894072) (lf 778273)) (node (lf 1614019) (lf 85766202294300) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004410478438940684) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 8560054936911655288840) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 2105535) (lf 8707709954294892953608) (lf 1138821)) (node (lf 1826959) (lf 85766403620892) (lf 9003056046445689634876) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1008892084880932892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893029) (lf 91265840758804) (lf 893029) (lf 893029))) (node (node (lf 900803497552822404) (lf 3391773) (lf 9002902897670079692812) (lf 900803497552822404)) (node (lf 8633913991695749628042) (lf 1008913531129298998) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 1135043453861691432) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 1004411579963850794) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187981) (lf 3342663) (lf 6936777503711955402790) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 1135030264486920288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 981902372551442496) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1099000917242314812) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 9002893911361545863218) (lf 7969822190145161576584)) (node (lf 35738222026797) (lf 9150404799263056248856) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360920) (lf 1062968266563772504) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1409359877) (lf 8658034801) (lf 846753699786293260) (lf 1409359877)) (node (lf 15100813465) (lf 1116999920441557020) (lf 8560280160873489334360) (lf 15100813465)) (node (lf 15638012103) (lf 8265123215508996046876) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 107758515421204) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3162407) (lf 846770192460890132) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 13422321728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974479) (lf 113263120072748) (lf 1974479) (lf 1974479)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999))) (node (node (lf 945853788618670227) (lf 3424599) (lf 7969903258232626429990) (lf 945853788618670227)) (node (lf 3825655849) (lf 1008885487810969616) (lf 3825655849) (lf 3825655849)) (node (lf 1549304248956297302) (lf 1080981571735781462) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139104933028069) (lf 1062957277017636932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 3473791) (lf 9002857885863061717048) (lf 14698111115)) (node (lf 8389107757) (lf 8043708241229526974488) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1004418174752014344) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 1099008066416705644) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 6936741460621285212172) (lf 4764803079)) (node (lf 127005875364007) (lf 136350381572136) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 102258876825640) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044900) (lf 129749620613140) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10537279629) (lf 3424565) (lf 945857082320945172) (lf 10537279629)) (node (lf 3959873587) (lf 113263120769102) (lf 3959873587) (lf 3959873587)) (node (lf 63228026216531) (lf 1117015860944044076) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 1004406083345154104) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159251) (lf 3408225) (lf 9002839863767970807850) (lf 12282159251)) (node (lf 66524816023593) (lf 9298140877041540218896) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564270233) (lf 8855446074954330406990) (lf 14564270233) (lf 14564270233)) (node (lf 16577781975) (lf 1044943972181205062) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 981891930814890000) (lf 8117513249515194957880) (lf 121506572230797)) (node (lf 1564855) (lf 837755296490520604) (lf 1564855) (lf 1564855)) (node (lf 15101305049) (lf 1004393985764278284) (lf 15101305049) (lf 15101305049)) (node (lf 139105067245789) (lf 1098953083653881864) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 7453313345080875483148) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 138549404860460) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941707) (lf 131954818023464) (lf 1941707) (lf 1941707)) (node (lf 1925227) (lf 1004421475300212774) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3440961) (lf 1098987168514752532) (lf 13892706439)) (node (lf 958515) (lf 1080977173353726030) (lf 958515) (lf 958515)) (node (lf 16443482323) (lf 1080966172667019322) (lf 16443482323) (lf 16443482323)) (node (lf 17248952553) (lf 1062972119954849848) (lf 17248952553) (lf 17248952553))) (node (node (lf 84626873552489231146975240) (lf 3260781) (lf 8707854088174666743850) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 1008889885857480728) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 122607895044152) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 1062972121162809418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 188431) (lf 107212584779800) (lf 8560172059089269456956) (lf 188431)) (node (lf 1613893) (lf 981870486713892892) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 8707664918298619166728) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138823) (lf 2056383) (lf 8707773004689676255240) (lf 1138823)) (node (lf 4362346525) (lf 89620667170844) (lf 9003056050843736145988) (lf 4362346525)) (node (lf 127008023060679) (lf 963880281889751068) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 105015306240020) (lf 15906709733) (lf 15906709733))) (node (node (lf 1812045835) (lf 3522845) (lf 8560280119092047478796) (lf 1812045835)) (node (lf 33538124898317) (lf 1135014320695902262) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 109963645501484) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1044957720505810986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1319057) (lf 3260747) (lf 7305739406784581795878) (lf 1319057)) (node (lf 101717107859607) (lf 1135043458626453624) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1135026961187029056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 909834889686761540) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 3539321) (lf 8707836078174203740210) (lf 3959660571)) (node (lf 4094124061) (lf 1008889885857677336) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 1004403881100640264) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302006923448) (lf 1044956066809110620) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 106501) (lf 8657969217) (lf 990868890009632780) (lf 106501)) (node (lf 1400995) (lf 100066497314856) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 102258474057768) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 111057050353684) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 828760191729549332) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 117658683621440) (lf 11745419407) (lf 11745419407)) (node (lf 16174932113) (lf 131954818023468) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 1004421476105519154) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329093) (lf 3211609) (lf 8707908129171172032550) (lf 1946329093)) (node (lf 35737953558553) (lf 963849490866372624) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272279) (lf 1080983770759037018) (lf 15101272279) (lf 15101272279)) (node (lf 1135043461982863588) (lf 1098986069003329604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944730714125) (lf 734172510832263184) (lf 7969876246530466807864) (lf 15944730714125)) (node (lf 12685099164) (lf 8265105198911463276568) (lf 12685099164) (lf 12685099164)) (node (lf 778319) (lf 1004423672310235144) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 6789032397843495747592) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 7969759128750899150860) (lf 4764917767)) (node (lf 1035927981531652258) (lf 10939269164) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 1135009369000722472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860028456) (lf 1004396186532397094) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1140973575) (lf 3473719) (lf 1062950674377408532) (lf 1140973575)) (node (lf 102816619585683) (lf 123158725419104) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512451469747699730) (lf 981884780365217846) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657395039200723052) (lf 909828286174543928) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429905047) (lf 3514795) (lf 8560136020396645777450) (lf 14429905047)) (node (lf 12416630936) (lf 702645109048705048) (lf 12416630936) (lf 12416630936)) (node (lf 9150593986187843141784) (lf 9150566962934502342742) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 1062972120894373958) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1080971122617221136) (lf 8560262128882793775160) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 963856087935942684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 860285394758287372) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 7969741112153366380552) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 8560117989505461846028) (lf 22541666230281)) (node (lf 58827831877675) (lf 927848737299611694) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713357) (lf 1117005965339246632) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3547567) (lf 1062968266563715092) (lf 9346855575561)) (node (lf 958521) (lf 1008923977362178134) (lf 958521) (lf 958521)) (node (lf 16443449541) (lf 1117002671233892410) (lf 16443449541) (lf 16443449541)) (node (lf 1990771) (lf 882808887433527356) (lf 1990771) (lf 1990771))) (node (node (lf 84628054252200188107194376) (lf 3375473) (lf 7305739413381651562546) (lf 84628054252200188107194376)) (node (lf 138001394393243) (lf 109961363685400) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 122610042732607) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1004421478253002834) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 963859940656201752) (lf 7748542341442337062972) (lf 1319067)) (node (lf 1459221259480481796) (lf 1134992876326191132) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925315) (lf 1004421473555382284) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 7453313342881852227592) (lf 1007735) (lf 1007735)))))) (node (node (node (node (node (lf 90117) (lf 909407) (lf 9002839845076273135624) (lf 90117)) (node (lf 1269911) (lf 1080953530968047640) (lf 8560262131081817030716) (lf 1269911)) (node (lf 1613957) (lf 7600896313666168111132) (lf 1613957) (lf 1613957)) (node (lf 1876069) (lf 1062954524816015372) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098951421956) (lf 3227925) (lf 7748479264659274694668) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 100066497396790) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941701) (lf 1008926169741606952) (lf 1941701) (lf 1941701)) (node (lf 15906726091) (lf 1004400584847409194) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 3293509) (lf 1062977062656868372) (lf 9731956877)) (node (lf 958485) (lf 1008926176385433690) (lf 958485) (lf 958485)) (node (lf 134154915823812) (lf 117661166649408) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986896947) (lf 1004421476776607804) (lf 7986896947) (lf 7986896947))) (node (node (lf 119307817394313) (lf 3506545) (lf 9002839868166017318962) (lf 119307817394313)) (node (lf 7010609527555859234970) (lf 1116976278525018136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 1004379691844468744) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238745) (lf 1062964968028889170) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 1958079) (lf 8560280116893024223240) (lf 1335435)) (node (lf 4362346513) (lf 963877533110681628) (lf 8707854103567829532742) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 1135017067730141212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 101161445556244) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3490079) (lf 9003074034455920082956) (lf 2885902347)) (node (lf 7315234829) (lf 981886984287633466) (lf 7315234829) (lf 7315234829)) (node (lf 16040714443) (lf 13422297132) (lf 16040714443) (lf 16040714443)) (node (lf 13429788193594314358828) (lf 1004403883919212594) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5570256915) (lf 3490127) (lf 8707691956389057855526) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 8264825971336519286800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 963883583377424462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566579) (lf 972885278027612228) (lf 8389566579) (lf 8389566579))) (node (node (lf 10537361555) (lf 3416479) (lf 9003056040948131495986) (lf 10537361555)) (node (lf 4362575917) (lf 963880281621315608) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1004410478170505224) (lf 15101304989) (lf 15101304989)) (node (lf 8255332443) (lf 1099000919389798492) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 9463472261) (lf 17249018097) (lf 6789149493632830849036) (lf 9463472261)) (node (lf 1368103) (lf 13423370280) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 123151745122344) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 122610042732564) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3359023) (lf 1044932977064558612) (lf 80999653353768227677749252)) (node (lf 1425552) (lf 131952334995520) (lf 1425552) (lf 1425552)) (node (lf 1843345) (lf 1008919572671741996) (lf 1843345) (lf 1843345)) (node (lf 16040943791) (lf 1044957721042681906) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175955) (lf 3490139) (lf 7231952432688632627242) (lf 3691175955)) (node (lf 4362543145) (lf 1008916277358231568) (lf 4362543145) (lf 4362543145)) (node (lf 136903762043081) (lf 1135030264822464608) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 837759150552727568) (lf 8560181064089500958776) (lf 33537050976269)) (node (lf 16912982172) (lf 9298140881439586730008) (lf 16912982172) (lf 16912982172)) (node (lf 1843297) (lf 1062972116733624328) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 8707493781512778776584) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3260681) (lf 6789203536828359393292) (lf 11208302727)) (node (lf 2751782921) (lf 119857706909740) (lf 2751782921) (lf 2751782921)) (node (lf 15772377291) (lf 131948912050216) (lf 15772377291) (lf 15772377291)) (node (lf 136905372803273) (lf 882796792805621798) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301985295) (lf 3440955) (lf 945859281344233492) (lf 5301985295)) (node (lf 1089973376418857106) (lf 136352865214584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16309248211) (lf 981894682144096310) (lf 16309248211) (lf 16309248211)) (node (lf 16175194345) (lf 972878680957845560) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619751945) (lf 3342691) (lf 8707755008982864412714) (lf 18143619751945)) (node (lf 16644513944) (lf 9297861658262689251352) (lf 16644513944) (lf 16644513944)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 972888576562495562) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270363) (lf 89620398538776) (lf 9003002001051137835064) (lf 270363)) (node (lf 581699) (lf 783712100156801052) (lf 581699) (lf 581699)) (node (lf 13060808272824844976194) (lf 1004406080392364044) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139104664527037) (lf 6789167505832317108232) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155659) (lf 2105591) (lf 7969840191345168711688) (lf 155659)) (node (lf 1237135) (lf 1135014318682636312) (lf 8707854098070271393852) (lf 1237135)) (node (lf 47834057990151) (lf 109961632284700) (lf 47834057990151) (lf 47834057990151)) (node (lf 860261) (lf 1098955282677751820) (lf 860261) (lf 860261))) (node (node (lf 684626317392527492) (lf 3375385) (lf 8707745985290935238668) (lf 684626317392527492)) (node (lf 1053944579064422562) (lf 981884785264377910) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1941645) (lf 1135030259721961512) (lf 1941645) (lf 1941645)) (node (lf 16846250187) (lf 882798991828877354) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940489) (lf 3227975) (lf 6936741474914936373286) (lf 9731940489)) (node (lf 30239992635415) (lf 1080987066810892384) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 136352864600128) (lf 48934106587207) (lf 48934106587207)) (node (lf 111830139851395719213236274) (lf 1044940129527726140) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972865490711134344) (lf 3309941) (lf 8707709977384637136946) (lf 972865490711134344)) (node (lf 9224227823600260169882) (lf 900819991233216536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567305453124927516) (lf 1004393985495842824) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141303956185273) (lf 1004423677678944344) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 8658067569) (lf 9003074032256896827400) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1008913529384468508) (lf 8707908148962381332554) (lf 10805813393)) (node (lf 128106595147973) (lf 8265105201110486532124) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 103360468844564) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3227941) (lf 1098969576328445972) (lf 10403029131)) (node (lf 25841409253391) (lf 1116994973108994106) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 131948912050220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 882803389875388466) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3277139) (lf 8560136018197622521894) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 7895909104260166680592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1135020369217814606) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104933028083) (lf 1004423676336767044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627475) (lf 3539325) (lf 8117414170323392626744) (lf 12550627475)) (node (lf 68723839311917) (lf 1117002668952191000) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810589) (lf 909801897895477256) (lf 1810589) (lf 1810589)) (node (lf 16980599003) (lf 1099005860212703327) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 8560036924712169029644) (lf 1006706695)) (node (lf 10847144907794660253702) (lf 123158389325864) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107668906121) (lf 100059853537320) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243881) (lf 127550328922132) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887652997285959254020) (lf 3506479) (lf 882806686598234132) (lf 9887652997285959254020)) (node (lf 16107552912) (lf 136352529055808) (lf 16107552912) (lf 16107552912)) (node (lf 16175079569) (lf 1008926169741606956) (lf 16175079569) (lf 16175079569)) (node (lf 8855513644349823500462) (lf 1098983324385181746) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 3277149) (lf 7969822195638356869162) (lf 10268893319)) (node (lf 8120639529) (lf 8265105194513416765456) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 8043744299713359953998) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 990900782491205702) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 109964250185744) (lf 8560199078488010473528) (lf 85837127663781805736280084)) (node (lf 516151) (lf 9150666008041444212760) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 105012755857420) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852565098911132447113276) (lf 846751500763037704) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 6936804511016068513804) (lf 11208417415)) (node (lf 3825541129) (lf 131952334995500) (lf 3825541129) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 117661166649384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 1004413778718703654) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892722831) (lf 3350935) (lf 1062952873400696852) (lf 13892722831)) (node (lf 7852204083) (lf 1008919577168183374) (lf 7852204083) (lf 7852204083)) (node (lf 14564352197) (lf 927843783054721082) (lf 14564352197) (lf 14564352197)) (node (lf 16175177961) (lf 1044936275599810616) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846101) (lf 3342697) (lf 9002920928561263624234) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 109961363652632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 14965792788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 1044946171204460618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 221207) (lf 878297595049787416) (lf 7305793462074738245692) (lf 221207)) (node (lf 1630403) (lf 109961632120860) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 891817738975625228) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 8707628889501600137224) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204357) (lf 2056439) (lf 9002857859474782650376) (lf 1204357)) (node (lf 8191210140627507527822) (lf 819744752848519196) (lf 9002902928456405270596) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1080949679992602652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 122606686879764) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 3440925) (lf 9002956940865608237068) (lf 900803498022609030)) (node (lf 4094009387) (lf 1080971125167358006) (lf 4094009387) (lf 4094009387)) (node (lf 1062970471896088716) (lf 100059853537324) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941613) (lf 1004421475568648234) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 3162443) (lf 9002812839971183280166) (lf 10805715081)) (node (lf 101717107957927) (lf 1117024662070427760) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1008923970718318656) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 891820491177246788) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878685320454280) (lf 3424633) (lf 9002902918560800620594) (lf 972878685320454280)) (node (lf 35738222026781) (lf 109961363849240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810651) (lf 1004400582565707784) (lf 1810651) (lf 1810651)) (node (lf 9445854497302812360888) (lf 1062972122102333528) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 73733) (lf 8658034785) (lf 882782497342128140) (lf 73733)) (node (lf 15100813457) (lf 1134996726765027356) (lf 8707908156658962727000) (lf 15100813457)) (node (lf 13490512009) (lf 8855446047466539712540) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 122608700391444) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3309863) (lf 909820588183601172) (lf 11476885643)) (node (lf 11745452199) (lf 13423370304) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 117661166649388) (lf 1695889) (lf 1695889)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677893651) (lf 3490135) (lf 8560262118987189125158) (lf 1677893651)) (node (lf 3825655833) (lf 1116971880478474256) (lf 3825655833) (lf 3825655833)) (node (lf 1549291054346977304) (lf 1117010368754810966) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980582645) (lf 1062957271447494724) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 3506559) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 8389107741) (lf 8265069170114444247064) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 972852292678778888) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 630578715964833800) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617368583) (lf 3293443) (lf 7231889365801174908940) (lf 2617368583)) (node (lf 127005338427527) (lf 138549404860456) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829174300683) (lf 109963645501480) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282160193960349040680) (lf 129757338238996) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537246853) (lf 3359031) (lf 972878680487821332) (lf 10537246853)) (node (lf 7717969971) (lf 113263121031246) (lf 7717969971) (lf 7717969971)) (node (lf 50033618214931) (lf 1135030259721961516) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 882806688410271800) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642899) (lf 3440993) (lf 7231970447087142141994) (lf 14429642899)) (node (lf 66524816023577) (lf 8855446040869469945872) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711884953) (lf 9150593980134220103758) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 1044957722384859206) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638221) (lf 1008895936393117712) (lf 8707809059874974351416) (lf 103914654638221)) (node (lf 1564847) (lf 85766202261532) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 860280996711710732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245757) (lf 6272640657369000624136) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3326221) (lf 7748461250260765179916) (lf 1122313)) (node (lf 1400875) (lf 138551552344108) (lf 1400875) (lf 1400875)) (node (lf 1663117) (lf 136352864600104) (lf 1663117) (lf 1663117)) (node (lf 7449976939) (lf 1004423674323501094) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892968591) (lf 3473729) (lf 990902974870536212) (lf 13892968591)) (node (lf 7852154901) (lf 1117005970372755534) (lf 7852154901) (lf 7852154901)) (node (lf 16443400389) (lf 1135009369000771642) (lf 16443400389) (lf 16443400389)) (node (lf 17248952553) (lf 1098979471933562936) (lf 17248952553) (lf 17248952553))) (node (node (lf 84628054252200188107210772) (lf 3309933) (lf 8707908131370195288106) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 1116976278524985368) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 107764958093380) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554777) (lf 1098989367538212938) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 778263) (lf 109962102767640) (lf 8707746011679214305340) (lf 778263)) (node (lf 178127595151426) (lf 1008892084880769052) (lf 178127595151426) (lf 178127595151426)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 1056891) (lf 9002812823478508863496) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1204359) (lf 2023663) (lf 7969939270536971042824) (lf 1204359)) (node (lf 6509830173) (lf 107212853215260) (lf 7969903275824812474438) (lf 6509830173)) (node (lf 127008023109831) (lf 981894680399265820) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 97862910623764) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3359007) (lf 8707854071681992327180) (lf 2885787659)) (node (lf 59927477723179) (lf 102265520652346) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322848423038629232654) (lf 927843783054671916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314408036) (lf 1062954526829281322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 3293515) (lf 7453313359374526644262) (lf 1204243)) (node (lf 135802102669479) (lf 5756068777307456864272) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1080987063388209216) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 909834883244310596) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 3187075) (lf 9002983983354093436978) (lf 6107144219)) (node (lf 8389107771) (lf 1080947480969347096) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 860290892048072712) (lf 14832853149) (lf 14832853149)) (node (lf 9445854496202495295672) (lf 1044957723861254236) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4630618117) (lf 8657838145) (lf 1044912086343385100) (lf 4630618117)) (node (lf 1466531) (lf 102265520603176) (lf 1466531) (lf 1466531)) (node (lf 14564270277) (lf 4295327784) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 122609103093780) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3309867) (lf 846774590507466772) (lf 1155085)) (node (lf 16040452263) (lf 119857706909760) (lf 16040452263) (lf 16040452263)) (node (lf 1843401) (lf 136352864600108) (lf 1843401) (lf 1843401)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 3277145) (lf 9003056034351061729318) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 981863889644290064) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384969) (lf 1117012567778066522) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 1099000917779185732) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 878287698908119056) (lf 8560172056890246201400) (lf 51129237069845)) (node (lf 16912982202) (lf 8855401009271242670104) (lf 16912982202) (lf 16912982202)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 6936606350433440595976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3457287) (lf 8117333081340843999244) (lf 4765048839)) (node (lf 1035923583015338118) (lf 13423108140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 13422297128) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803303) (lf 860285396503117862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154255887) (lf 3506487) (lf 1098979471933243412) (lf 3154255887)) (node (lf 133603213631667) (lf 123158724870211) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668770955282) (lf 1008906378532094006) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200723048) (lf 1004413779926663224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7896026202252887867526) (lf 3539297) (lf 8707709972986590625834) (lf 7896026202252887867526)) (node (lf 16644513974) (lf 900805697581842456) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 9298140915524447191126) (lf 1794139) (lf 1794139)) (node (lf 66528440295513) (lf 1098987168514957382) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 990895282853224602) (lf 1116999919636250640) (lf 8707836081472738623544) (lf 990895282853224602)) (node (lf 11806492703664705601568) (lf 1008892084880736284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 801717705861644300) (lf 876647) (lf 876647)) (node (lf 141304224719069) (lf 8117315064743311228936) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 8707691942095406694412) (lf 79790579942186610048679940)) (node (lf 10994736881380318609451) (lf 963877534318641198) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15906611403) (lf 981902372551442472) (lf 15906611403) (lf 15906611403)) (node (lf 8255266891) (lf 1098983323579875366) (lf 8255266891) (lf 8255266891))) (node (node (lf 18143082815497) (lf 3178821) (lf 1098997064119549972) (lf 18143082815497)) (node (lf 7852204053) (lf 1080981571400237142) (lf 7852204053) (lf 7852204053)) (node (lf 16443482309) (lf 1135017069743407162) (lf 16443482309) (lf 16443482309)) (node (lf 7986913395) (lf 1004410481660166204) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462601) (lf 3408241) (lf 7748461271151486107698) (lf 101715094462601)) (node (lf 102816351084699) (lf 963853888912719896) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 122610311200831) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 990907373118521426) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319063) (lf 963877532842246168) (lf 8560199080687033729084) (lf 1319063)) (node (lf 1459221259480481796) (lf 819740898383806492) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925283) (lf 990868890211549196) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 7969822176946659196936) (lf 1007727) (lf 1007727)))))) (node (node (node (node (node (lf 155653) (lf 909375) (lf 7231970428395444469768) (lf 155653)) (node (lf 1269903) (lf 1080971123154092056) (lf 8707836083671761879100) (lf 1269903)) (node (lf 15369543813) (lf 8264979100320919928860) (lf 15369543813) (lf 15369543813)) (node (lf 7315726437) (lf 1062926485121916940) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3277077) (lf 7969840193544191967244) (lf 84122371432583)) (node (lf 129205167055019) (lf 107214598045750) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613965) (lf 1117012562409111592) (lf 1613965) (lf 1613965)) (node (lf 15906726059) (lf 1004403883382341674) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956873) (lf 3342661) (lf 1099005860212703252) (lf 9731956873)) (node (lf 11363716799950966112276) (lf 1080983770423492698) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134155184259268) (lf 119860189937728) (lf 134155184259268) (lf 134155184259268)) (node (lf 8255332435) (lf 990895278490615868) (lf 8255332435) (lf 8255332435))) (node (node (lf 119309428072601) (lf 3539313) (lf 7969840214434912895026) (lf 119309428072601)) (node (lf 9224227824150620029098) (lf 1134990677302935576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 105012487421960) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 1062972121699680338) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 1827007) (lf 8707854069482969071624) (lf 1597579)) (node (lf 6509830161) (lf 981874339434151964) (lf 9002956974950468698186) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 7896134290838605381660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008067021611204) (lf 122607894986772) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5033385995) (lf 3522847) (lf 828753594659684372) (lf 5033385995)) (node (lf 59927477723149) (lf 1008908582051905594) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 113254932676652) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 860290894866645042) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570453523) (lf 3162451) (lf 9002839861568947552294) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 702640709660016656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 981897981886939214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 1004421477313478724) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537361547) (lf 3441021) (lf 9003074055346641010738) (lf 10537361547)) (node (lf 4362575901) (lf 981894680130830360) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 891787499385962504) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 1062977062656868447) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221568645) (lf 17249018081) (lf 6936723446222775697420) (lf 13221568645)) (node (lf 30239724216359) (lf 113260637044776) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 131948911886376) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266164902) (lf 120952655151124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887580933094851559428) (lf 3408175) (lf 1062947375842476052) (lf 9887580933094851559428)) (node (lf 1966254) (lf 131948912074816) (lf 1966254) (lf 1966254)) (node (lf 1974417) (lf 1008923970718318636) (lf 1974417) (lf 1974417)) (node (lf 16040911055) (lf 1062954527366152242) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838659603) (lf 3539291) (lf 7305739408983605051434) (lf 5838659603)) (node (lf 4362543129) (lf 1117002668415320080) (lf 4362543129) (lf 4362543129)) (node (lf 119311441666201) (lf 1117024662405972080) (lf 119311441666201) (lf 119311441666201)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 89619861864464) (lf 7748542339243313807416) (lf 51129237020685)) (node (lf 1564735) (lf 8855446045267516456984) (lf 1564735) (lf 1564735)) (node (lf 70925010313305) (lf 1098983321566609416) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792889672658419772) (lf 9002641686692668473352) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 6936777489418304241676) (lf 13355786375)) (node (lf 7046766631) (lf 123156241842220) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 136347495432232) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063176) (lf 1004410480183771174) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956875) (lf 3473723) (lf 972880879511109652) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 138551888470140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698569875) (lf 1117002670965456950) (lf 14698569875) (lf 14698569875)) (node (lf 16175194345) (lf 1004421476508172344) (lf 16175194345) (lf 16175194345))) (node (node (lf 48930482233365) (lf 3178857) (lf 9002902914162754109482) (lf 48930482233365)) (node (lf 1531963) (lf 83565836828696) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9298167939321234718810) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621024345) (lf 1004421477716131914) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 270359) (lf 107212584583192) (lf 8707908139066776682552) (lf 270359)) (node (lf 614467) (lf 819740897712635932) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 6936741458422261956616) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 9518817189505810874372) (lf 2105583) (lf 8117414143935113560072) (lf 9518817189505810874372)) (node (lf 1564823) (lf 89620666974236) (lf 9003002003250161090620) (lf 1564823)) (node (lf 12027736550504854511682) (lf 927827290380304412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852630117) (lf 1099000914021089292) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3424537) (lf 7969885229540465754124) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 981891933365026870) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906611397) (lf 1117024657037197352) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940489) (lf 3260743) (lf 7453250308979743342630) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 1080987068958376032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587159) (lf 138551887888448) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 1044957721713770556) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320454294) (lf 3252619) (lf 9002857882564526833714) (lf 972878685320454294)) (node (lf 1548349) (lf 8264961083723387158552) (lf 1548349) (lf 1548349)) (node (lf 1567320846489067548) (lf 860280996443275272) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141303956054201) (lf 1044953867785855064) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1089541) (lf 8658067553) (lf 765688905285664780) (lf 1089541)) (node (lf 15100813469) (lf 1080953531236483100) (lf 8560262143176444936274) (lf 15100813469)) (node (lf 110514274869385) (lf 8855401011470265925660) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 122608163454996) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3309861) (lf 801734195516096532) (lf 11476770955)) (node (lf 61026049810471) (lf 1135009371618508858) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695945) (lf 136347495432236) (lf 1695945) (lf 1695945)) (node (lf 16980484325) (lf 1004410480989077554) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 3342675) (lf 8707709970787567370278) (lf 14161240211)) (node (lf 1515577) (lf 79167790317584) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 981902379933450326) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114419) (lf 1044942872669577284) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698111123) (lf 3359103) (lf 8560136028093227171896) (lf 14698111123)) (node (lf 68723839311901) (lf 1135017067461705752) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 1004413776705437704) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 1099005867393450088) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 9002758782482003574796) (lf 1543577607)) (node (lf 10847144912192706764806) (lf 131952334995496) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8560262138234951729288) (lf 109963377033256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500754985) (lf 127558314950676) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652997286160605188) (lf 3522863) (lf 891813885987192852) (lf 9887652997286160605188)) (node (lf 1966224) (lf 138549404860480) (lf 1966224) (lf 1966224)) (node (lf 1080987069697294480) (lf 1135026961187029036) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974385) (lf 1098976173398679602) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 3318163) (lf 8117396148228301717546) (lf 12282175639)) (node (lf 8120639513) (lf 8265123208911926280208) (lf 8120639513) (lf 8120639513)) (node (lf 15101272217) (lf 8265105228598277226574) (lf 15101272217) (lf 15101272217)) (node (lf 16577880279) (lf 990900776048754758) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 927848735286345744) (lf 8707773031077955321912) (lf 85837127663781805736280076)) (node (lf 516143) (lf 9298275989428408090648) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 76972189450252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 990866690986377224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 7231952416195958210572) (lf 13355901063)) (node (lf 7046897705) (lf 136350381572140) (lf 7046897705) (lf 7046897705)) (node (lf 1663173) (lf 119860189937704) (lf 1663173) (lf 1663173)) (node (lf 1117024664621465800) (lf 1004418176765280294) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11745222795) (lf 3375425) (lf 1098981670956531732) (lf 11745222795)) (node (lf 499763) (lf 1008919579315667022) (lf 499763) (lf 499763)) (node (lf 16443449555) (lf 963872580610555962) (lf 16443449555) (lf 16443449555)) (node (lf 17248952557) (lf 1044957721445335096) (lf 17248952557) (lf 17248952557))) (node (node (lf 48930482233353) (lf 3178861) (lf 9002956957358282653738) (lf 48930482233353)) (node (lf 94905178124558541550600218) (lf 963853888912687128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 122606687084582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 1044957722653294666) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 221199) (lf 878301993096364056) (lf 7748515319844572790844) (lf 221199)) (node (lf 1663171) (lf 927827290380140572) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 6789203534629336137736) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335429) (lf 2056431) (lf 8707754990291166740488) (lf 1335429)) (node (lf 2214830105) (lf 878301993364799516) (lf 9002956971651933814852) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1134992876326354972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958565) (lf 105014769303572) (lf 958565) (lf 958565))) (node (node (lf 900803498022609028) (lf 3473693) (lf 8560262104693537964044) (lf 900803498022609028)) (node (lf 3020251149) (lf 1116999922186387510) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1116992771199516716) (lf 1695823) (lf 1695823)) (node (lf 62129722712109) (lf 990885382885965866) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10805715081) (lf 3195211) (lf 6936804525309719674918) (lf 10805715081)) (node (lf 101717107957911) (lf 1135039058432458864) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 1080981565829988416) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 891820484734795844) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3449251) (lf 9002920932959310135346) (lf 1269787)) (node (lf 68723839311931) (lf 963853888912883736) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 860288693024784392) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812229816) (lf 1098997064119607384) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630585349) (lf 8658034753) (lf 891789696731086860) (lf 4630585349)) (node (lf 1008894837687255184) (lf 1135014318951071772) (lf 9003074076237361938520) (lf 1008894837687255184)) (node (lf 128107668906183) (lf 9298167905236374257692) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 108858027065364) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3326247) (lf 1062942977795899412) (lf 13624369291)) (node (lf 11745452175) (lf 113260637044800) (lf 11745452175) (lf 11745452175)) (node (lf 15101190345) (lf 119860189937708) (lf 15101190345) (lf 15101190345)) (node (lf 7584210991) (lf 1004418177570586674) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946329107) (lf 3539287) (lf 8560280133385698639910) (lf 1946329107)) (node (lf 8120639543) (lf 109960826814480) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248486510616) (lf 1135024767264325718) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712114405) (lf 1062972120760156228) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 3539327) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 9150512885654113337368) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 1004421473286946824) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 6124949611188743929864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7305676342096147333132) (lf 4764852231)) (node (lf 127005875298439) (lf 100066497314860) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519692063694914) (lf 1008908577555300392) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196222757368004648) (lf 134153237331988) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 702640716170477700) (lf 3408183) (lf 990893079265738772) (lf 702640716170477700)) (node (lf 3959840787) (lf 117661167542358) (lf 3959840787) (lf 3959840787)) (node (lf 12470512453668972421186) (lf 8265105211006091182126) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242088) (lf 1004410481391730744) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 3473761) (lf 7969840210036866383914) (lf 12282159239)) (node (lf 66524279021593) (lf 702645107438092312) (lf 66524279021593) (lf 66524279021593)) (node (lf 136904298930329) (lf 8265123247394833252438) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577650871) (lf 1062958376529264710) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 1008913528579162128) (lf 9002956965054864048184) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 109961632088092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 6789149491433807593480) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 22541129293831) (lf 3375377) (lf 7969822179145682452492) (lf 22541129293831)) (node (lf 32438747504683) (lf 109962841055278) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832722117) (lf 138551887888424) (lf 14832722117) (lf 14832722117)) (node (lf 8255283307) (lf 1044926379995160614) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842263877932630150) (lf 3506497) (lf 1098989367538040852) (lf 7600842263877932630150)) (node (lf 499769) (lf 1135020368882270286) (lf 499769) (lf 499769)) (node (lf 14832836805) (lf 981894682412531770) (lf 14832836805) (lf 14832836805)) (node (lf 1974505) (lf 1099000916973879352) (lf 1974505) (lf 1974505))) (node (node (lf 84628054252196339615170568) (lf 3342701) (lf 6936804531906789441586) (lf 84628054252196339615170568)) (node (lf 103916399583387) (lf 1134990677302902808) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 122608834625599) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 1099000918181838922) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778255) (lf 109964250251288) (lf 7453376421863937851452) (lf 778255)) (node (lf 178125514752004) (lf 1080949679992438812) (lf 178125514752004) (lf 178125514752004)) (node (lf 1892515) (lf 1004418175020449804) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 6936804508817045258248) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1335431) (lf 2023647) (lf 8117540244724680163336) (lf 1335431)) (node (lf 2214797329) (lf 109964250284060) (lf 9002920943954426413126) (lf 2214797329)) (node (lf 127008023044231) (lf 1008916278163537948) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 122607492284436) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3408159) (lf 9003001976861882023948) (lf 5033271307)) (node (lf 59926403964941) (lf 107214866481210) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 1008908577555300396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429734148749317144620) (lf 1062972119015325738) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3422724115) (lf 3342667) (lf 7969822193439333613606) (lf 3422724115)) (node (lf 100617327796375) (lf 684626312492679184) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1117015860944044096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644179) (lf 3219847) (lf 8560280139982768406578) (lf 3959644179)) (node (lf 33539064438813) (lf 1116976278525181976) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 1004406080123928584) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 1062970465587028060) (lf 2056315) (lf 2056315)))) (node (node (node (lf 172037) (lf 17249050873) (lf 1062926485121302540) (lf 172037)) (node (lf 368681) (lf 10939269160) (lf 368681) (lf 368681)) (node (lf 15638012101) (lf 13422133288) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 115455096930324) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3326251) (lf 891810587452260372) (lf 15944059559947)) (node (lf 16040452239) (lf 119859854393408) (lf 16040452239) (lf 16040452239)) (node (lf 1974473) (lf 138551887888428) (lf 1974473) (lf 1974473)) (node (lf 16175194319) (lf 990889780932476978) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 3293529) (lf 7453286339975785627690) (lf 1237015)) (node (lf 31339772715033) (lf 1008885487811166224) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885015) (lf 1135026966287581274) (lf 16711885015) (lf 16711885015)) (node (lf 8121147507) (lf 909835989198389318) (lf 8121147507) (lf 8121147507))) (node (node (lf 51129237069837) (lf 89619861667856) (lf 8707746009480191049784) (lf 51129237069837)) (node (lf 138551150198940) (lf 9298122867041077215256) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 1044957718224109576) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 7969624018563054534664) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 79187223900077411688054791) (lf 3178761) (lf 8560054939110678544396) (lf 79187223900077411688054791)) (node (lf 1035927981061849222) (lf 13423370284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 113254932676648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 1004400584578973734) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301739535) (lf 3522871) (lf 882808885621522452) (lf 5301739535)) (node (lf 837769598262853778) (lf 123158725681248) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698602707) (lf 1080963973643763766) (lf 14698602707) (lf 14698602707)) (node (lf 1657395039200706664) (lf 945857083193573432) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1253401) (lf 3162467) (lf 7453367404769078444074) (lf 1253401)) (node (lf 136351858475160) (lf 7600761203478323494936) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398278219) (lf 8855446079352376918102) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122665) (lf 1099000917913403462) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117414157133615939724) (lf 1134996725959720976) (lf 9002983986652628320312) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 1080949679992406044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 8560036922513145774088) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9739988966106397196292) (lf 3490065) (lf 9002839847275296391180) (lf 9739988966106397196292)) (node (lf 10994736874783114616842) (lf 1008913530592428078) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832722061) (lf 1008923970718318632) (lf 14832722061) (lf 14832722061)) (node (lf 7181262891) (lf 1098969576328912934) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224996691971784716) (lf 3195205) (lf 1044956066809085972) (lf 1224996691971784716)) (node (lf 499733) (lf 1117010368419266646) (lf 499733) (lf 499733)) (node (lf 1098999269854691524) (lf 8265069188806141919290) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679251) (lf 891817742196850748) (lf 7852679251) (lf 7852679251))) (node (node (lf 119307280507017) (lf 3441009) (lf 7969822200036403380274) (lf 119307280507017)) (node (lf 138001260109995) (lf 981868287690637336) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 127558314950719) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 1004423677276291154) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319055) (lf 981891931351760920) (lf 8560235109484052758588) (lf 1319055)) (node (lf 1646789) (lf 900819991501651996) (lf 1646789) (lf 1646789)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 90119) (lf 115457138689183988937637950) (lf 7305757404690416893960) (lf 90119)) (node (lf 1564827) (lf 1116999920173121560) (lf 9002983988851651575868) (lf 1564827)) (node (lf 1630279) (lf 8855274910680699322396) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1062972117002059788) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3293461) (lf 8560136003903971360780) (lf 84122371432581)) (node (lf 129204361715851) (lf 109964250497078) (lf 129204361715851) (lf 129204361715851)) (node (lf 1941725) (lf 1080987063388209192) (lf 1941725) (lf 1941725)) (node (lf 16040943819) (lf 1004406082405629994) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187983) (lf 3162439) (lf 1099008059235991572) (lf 1187983)) (node (lf 1499191) (lf 1117012567442522202) (lf 1499191) (lf 1499191)) (node (lf 134155184308420) (lf 123158724870208) (lf 134155184308420) (lf 134155184308420)) (node (lf 8255332403) (lf 1004423675799896124) (lf 8255332403) (lf 8255332403))) (node (node (lf 119309428007049) (lf 3539315) (lf 8117414167024857743410) (lf 119309428007049)) (node (lf 9224227824150620029082) (lf 900815593186639896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 74773166194696) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641107641) (lf 1099000918718709842) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 9445859000902036996286) (lf 8707908112678497615880) (lf 1335443)) (node (lf 6510092321) (lf 981891931620196380) (lf 8560262138778398425162) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 8265069172313467502620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 103358321360916) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3178789) (lf 846767993437601812) (lf 5033517067)) (node (lf 11068532865973856059404) (lf 1008913531397734458) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131405532717255) (lf 117653516058668) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 1004406082942500914) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013723795) (lf 3195219) (lf 7969840207837843128358) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 702640711002193936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1008919579651211342) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 990899682979577924) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550643867) (lf 3473789) (lf 7231970454783723536440) (lf 12550643867)) (node (lf 8389140541) (lf 1008916277895102488) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218653) (lf 1004411577682149384) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 1062977070374420584) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 107761535877253) (lf 17248952545) (lf 7969741114352389636108) (lf 107761535877253)) (node (lf 10846928735012546469894) (lf 117660831105064) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564270217) (lf 136347495268392) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 122610311200788) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3440943) (lf 1098976173398310932) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 131954482479168) (lf 16107552912) (lf 16107552912)) (node (lf 16175079625) (lf 1080981565829988396) (lf 16175079625) (lf 16175079625)) (node (lf 16040911023) (lf 1062972119552196658) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 3178845) (lf 7453313361573549899818) (lf 5838921751)) (node (lf 8120705081) (lf 1135017066924834832) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043033) (lf 1135039060915486832) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 972886377539240006) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 107212047908880) (lf 7969903268128231079992) (lf 51131384569877)) (node (lf 532543) (lf 9150593950447406153752) (lf 532543) (lf 532543)) (node (lf 53332555800609) (lf 1098953083654496264) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792889672658288700) (lf 801715503818244104) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 8117369110137863028748) (lf 11208351879)) (node (lf 31338833174537) (lf 123151745310764) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 138546787123240) (lf 15772246155) (lf 15772246155)) (node (lf 1117024664621465828) (lf 1004411579695415334) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956871) (lf 3506491) (lf 990895278289027092) (lf 9731956871)) (node (lf 466995) (lf 963883583041880142) (lf 466995) (lf 466995)) (node (lf 8929206034056095482002) (lf 1135017069474971702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974511) (lf 990893079265796152) (lf 1974511) (lf 1974511))) (node (node (lf 31337759285257) (lf 3211625) (lf 8560199070791429079082) (lf 31337759285257)) (node (lf 33539064487979) (lf 819738698689347608) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 9298240000213807661152) (lf 67626072629275) (lf 67626072629275)) (node (lf 66527500640313) (lf 990902975072010314) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270351) (lf 89620398571544) (lf 9003056044246666379320) (lf 270351)) (node (lf 680003) (lf 837755296490553372) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 882782499154460684) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 7453250292487068925960) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 2105567) (lf 8560136001704948105224) (lf 1106053)) (node (lf 1826967) (lf 89620667007004) (lf 8707908141265799938108) (lf 1826967)) (node (lf 12027664488512300269574) (lf 963856087936139292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315693637) (lf 105014500835348) (lf 7315693637) (lf 7315693637))) (node (node (lf 900799099506311300) (lf 3490073) (lf 8707754992490189996044) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 1008906383028650038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832672909) (lf 1135039055815114792) (lf 14832672909) (lf 14832672909)) (node (lf 15772246187) (lf 891817740988891178) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715085) (lf 3293511) (lf 8560054953404329705510) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1117015865977405536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1008919572671742016) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846332147) (lf 1062972120223285308) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 3375481) (lf 7748515314347014651954) (lf 972878684850667656)) (node (lf 4362575931) (lf 8855256894083166552088) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 1004396184519131144) (lf 15101305051) (lf 15101305051)) (node (lf 136904835801273) (lf 1044957723592818776) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 872488965) (lf 8658067521) (lf 828739301008375820) (lf 872488965)) (node (lf 10805780625) (lf 1080971123422527516) (lf 8707854110164899299410) (lf 10805780625)) (node (lf 14564270279) (lf 9298122869240100470812) (lf 14564270279) (lf 14564270279)) (node (lf 7047274535) (lf 107764957872148) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3326245) (lf 828755793682972692) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 13423108160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843407) (lf 138546787123244) (lf 1843407) (lf 1843407)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3359063) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 4362543159) (lf 109960826781712) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769369) (lf 1008923977697722454) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549875) (lf 1044957722250641476) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 3383707) (lf 8707709980683172020280) (lf 12550627467)) (node (lf 4094009373) (lf 7896134288639582126104) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 945830694914506760) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 1099008059235991647) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 6789167508031340363788) (lf 2617319431)) (node (lf 100617059360903) (lf 131954482479144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1116992771199516712) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 129755190755348) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537246859) (lf 3375413) (lf 909828284765110292) (lf 10537246859)) (node (lf 1466419) (lf 138551552344128) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1080987063388209196) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1099000916571226162) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3375457) (lf 8707691958588081111082) (lf 14429659287)) (node (lf 35737953443865) (lf 9150566924451595370512) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885001) (lf 8265123242996786741326) (lf 16711885001) (lf 16711885001)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186381) (lf 963877532305375248) (lf 9002920936257845018680) (lf 103914386186381)) (node (lf 1564859) (lf 85764860084252) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450662432) (lf 122604941901836) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245805) (lf 1062924286098046984) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3260685) (lf 7305739392490930634764) (lf 13356032135)) (node (lf 7046766601) (lf 136352529055788) (lf 7046766601) (lf 7046766601)) (node (lf 1810635) (lf 123158724870184) (lf 1810635) (lf 1810635)) (node (lf 1117024664621449416) (lf 972868785353195558) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222791) (lf 3408193) (lf 1098986069003108372) (lf 11745222791)) (node (lf 417813) (lf 1080977171206242382) (lf 417813) (lf 417813)) (node (lf 14832787653) (lf 1008908577555349562) (lf 14832787653) (lf 14832787653)) (node (lf 1974509) (lf 1062950674377728056) (lf 1974509) (lf 1974509))) (node (node (lf 48932092846089) (lf 3244397) (lf 8707836073776157229098) (lf 48932092846089)) (node (lf 103916399648939) (lf 981868287690604568) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 122607492390962) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955257345633878072) (lf 1062960569982378058) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 778267) (lf 89620398735384) (lf 7969876248729490063420) (lf 778267)) (node (lf 1728707) (lf 963856087935975452) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 6936777487219280986120) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 2056415) (lf 7969903241739952013320) (lf 1597573)) (node (lf 2214830097) (lf 837759151358033948) (lf 8707908145663846449220) (lf 2214830097)) (node (lf 118211393167559) (lf 927851484870721564) (lf 118211393167559) (lf 118211393167559)) (node (lf 827461) (lf 122606955347988) (lf 827461) (lf 827461))) (node (node (lf 1138699) (lf 3490077) (lf 8707836057283482812428) (lf 1138699)) (node (lf 7315234859) (lf 1135007172595253302) (lf 7315234859) (lf 7315234859)) (node (lf 61028197556295) (lf 102258876825644) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 1004423674591936554) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187977) (lf 3244363) (lf 7231952430489609371686) (lf 1187977)) (node (lf 135802102669491) (lf 1135039060579942512) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1080983764853276736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1004411581708681284) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378259) (lf 3506553) (lf 8117540267814424346674) (lf 1946378259)) (node (lf 4094124077) (lf 981868287690801176) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 828737104602660872) (lf 14832853149) (lf 14832853149)) (node (lf 9187586568371679461560) (lf 1099000919121363032) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1409392645) (lf 8657969249) (lf 945832893064839180) (lf 1409392645)) (node (lf 1368227) (lf 10939105320) (lf 9003074085033454960744) (lf 1368227)) (node (lf 119310502125705) (lf 100059182366760) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 122608834625556) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3162411) (lf 1098971775351734292) (lf 13624500363)) (node (lf 16040452267) (lf 113262784528448) (lf 16040452267) (lf 16040452267)) (node (lf 13893181585) (lf 123158724870188) (lf 13893181585) (lf 13893181585)) (node (lf 7449731119) (lf 972875382422962226) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946361877) (lf 3178841) (lf 8707854085975643488294) (lf 1946361877)) (node (lf 35737953558569) (lf 109960826978320) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956297240) (lf 1008926176720978010) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980549861) (lf 1098986074036666436) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 878285499884830736) (lf 7748515317645549535288) (lf 1286173)) (node (lf 139100906021021) (lf 9298086838244058185752) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 990896930509520904) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 6272523563778688778248) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617434119) (lf 3326211) (lf 7453250294686092181516) (lf 2617434119)) (node (lf 819750800901554310) (lf 102265520603180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 1116994970222805032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605860044840) (lf 134155384815636) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1171471) (lf 3424567) (lf 1044936275599491092) (lf 1171471)) (node (lf 7718002739) (lf 119860190797914) (lf 7718002739) (lf 7718002739)) (node (lf 12470404365078690807826) (lf 109963377115190) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657386792662171752) (lf 1004411580903374904) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642887) (lf 3490145) (lf 8117414162626811232298) (lf 14429642887)) (node (lf 136901614297241) (lf 702645107706527768) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903761928345) (lf 8855419057754612645974) (lf 136903761928345) (lf 136903761928345)) (node (lf 9150697582724241866934) (lf 1062958370959122502) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 846764701413228684) (lf 1080953530431176720) (lf 8117540271112959230008) (lf 846764701413228684)) (node (lf 11806492703664705601592) (lf 927827290380107804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 1004396184787566604) (lf 876645) (lf 876645)) (node (lf 139105067049149) (lf 6936723444023752441864) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13745036271621) (lf 3408145) (lf 8117396131735627300876) (lf 13745036271621)) (node (lf 25841543503883) (lf 109964250431534) (lf 25841543503883) (lf 25841543503883)) (node (lf 15906463941) (lf 1008919572671741992) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 1044957720237375526) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3522881) (lf 990910671452045332) (lf 1187857)) (node (lf 466965) (lf 981902379597906006) (lf 466965) (lf 466965)) (node (lf 16443482329) (lf 1008916280176803898) (lf 16443482329) (lf 16443482329)) (node (lf 2105585) (lf 882810542942093372) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 3285391) (lf 7231952437086679138354) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 83567179038744) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 122609640030271) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456473) (lf 972892974609006674) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614215221262) (lf 927848735823216664) (lf 7748524327043827548220) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 1116978477548273692) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990891) (lf 972854491702034444) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 7231952413996934955016) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1597575) (lf 2023615) (lf 8560262102494514708488) (lf 1597575)) (node (lf 4362346521) (lf 927831143905607708) (lf 7969939304621831503942) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 1080973872201596956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443613413) (lf 101159298072596) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3440927) (lf 8707908114877520871436) (lf 2885804043)) (node (lf 4094009357) (lf 927843788759089210) (lf 4094009357) (lf 4094009357)) (node (lf 12322920488879339913230) (lf 1080966172666970156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314407980) (lf 1099000916034355242) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5570207763) (lf 3359055) (lf 8117396146029278461990) (lf 5570207763)) (node (lf 135801968418983) (lf 900803498021683216) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1135030259721961536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 945863680263340100) (lf 2007157) (lf 2007157))) (node (node (lf 3959644171) (lf 3375485) (lf 9003001997752602951730) (lf 3959644171)) (node (lf 68723570860077) (lf 1134990677303099416) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 882810539452432392) (lf 1843421) (lf 1843421)) (node (lf 8389615707) (lf 1062972122370768988) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630683653) (lf 17249050865) (lf 1098955282677137420) (lf 4630683653)) (node (lf 827433) (lf 13086752808) (lf 827433) (lf 827433)) (node (lf 13490495625) (lf 113254932512808) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 122609640030228) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 3375405) (lf 945853783786012692) (lf 24740152582155)) (node (lf 8781505959233624260750) (lf 123156241842240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 963883575726948396) (lf 1646737) (lf 1646737)) (node (lf 16175194287) (lf 1004423675128807474) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 3359067) (lf 9002812842170206535722) (lf 3691192343)) (node (lf 66524279136297) (lf 963880281084444688) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384921) (lf 1080987069293920352) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 909835982755938374) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 89619861700624) (lf 9002893914660080746552) (lf 18143888187405)) (node (lf 138551150198940) (lf 8265123213309972791320) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 1062954524547579912) (lf 1827031) (lf 1827031)) (node (lf 70926889492573) (lf 8117197971152999383048) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 8707628891700623392780) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 113260637044780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 117653516058664) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 1004403883113906214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723147) (lf 3359035) (lf 891816085010481172) (lf 5301723147)) (node (lf 1089973376620322978) (lf 131954818703472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16309215443) (lf 1116992771199598646) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1004418177973239864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 3195235) (lf 8707746001783609655338) (lf 13745439023113)) (node (lf 136351858475160) (lf 8043483061248158040088) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398278171) (lf 9298167937122211463254) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077785) (lf 945866978798223434) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 990895282651873420) (lf 1135014318145765392) (lf 8560280143281303289912) (lf 990895282651873420)) (node (lf 1597507) (lf 1116978477548240924) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 1004403881369075724) (lf 843843) (lf 843843)) (node (lf 141304224653501) (lf 8707610875103090622472) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061023700435124228) (lf 3522833) (lf 7305757406889440149516) (lf 9740061023700435124228)) (node (lf 10994736881380184383498) (lf 1080971124630487086) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15906463885) (lf 1117010363385823272) (lf 15906463885) (lf 15906463885)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224996691971784712) (lf 3227973) (lf 1062970465587003412) (lf 1224996691971784712)) (node (lf 958525) (lf 1135024766928781398) (lf 958525) (lf 958525)) (node (lf 120960776290500) (lf 8265105217603160948794) (lf 120960776290500) (lf 120960776290500)) (node (lf 7852679219) (lf 1004411581171810364) (lf 7852679219) (lf 7852679219))) (node (node (lf 119309428007063) (lf 3457393) (lf 8560118010396182773810) (lf 119309428007063)) (node (lf 138001260109979) (lf 1008889885857513496) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 860264503768612872) (lf 1810525) (lf 1810525)) (node (lf 141303956283609) (lf 1044950569250971730) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1564833) (lf 1008895936929988632) (lf 8707809062073997606972) (lf 1564833)) (node (lf 13490495621) (lf 837755296893321244) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 1044912086343999500) (lf 1990819) (lf 1990819)) (node (lf 1007679) (lf 8560117987306438590472) (lf 1007679) (lf 1007679)))))))
set_option maxRecDepth 524288 in
private def p35599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f42bd534d87d64d329a4c35726914c3e11c930ea4e316fc93841e184760782943c3d1250d1a8e11b86a2a6b3186c39c535792a622364ca888c84b7190c12d5355807e4a429a9c5f10e7124ce4ac893291af265446b535180ce084a4c5c90313154d3e15a80b105194d360378643084d03be07780ed00554d2e2f9801f25894d261e8874b029a0c9a5c5c5b31076172a19ec33d17162dac19c8c4c97170d3c5c5433d9726335c19e8c5aa68f08641c9819903954d160d880e504254d0e10d895b0396226647c8898a65f089c9975341845e062299fc7ad0709173e2d985cea67b18e4335533b8d761ae4300432387a20534191533792a6264e4ca89929f9b4cdc7e681c703923eca7e6cfcd03863efa99cc6390ccd4cde7e58fbb038a403299ac2bb0dca0b12999c80b10261f9a998c3ef07d2140a997c5b31076172c95d83da870f0f3c1c3532d83f2080c0c4532b8cf2026c2f1827d12c622f647588bca65308041078188a64f005c00f808aa64b4c7c99053238036022a990c06304b94c7e320863d104d4c761148188a6371eb41c352b1907e4ac25c5cb8b066e2e4a98cc96910cb2534432525f846e18e412c48c3a4be230a98bc0db05614c5611583b70b5e4c421c4c3cf07114c4e1e787ad07114c460d381dca61f1a3c05b828ea61b20a439287c6a603026c33c80c326024c12985c6090ca94c2636386c30c014c1e2858534a60b026c13f528b853a4a2a981c52d0a5635021fcc60907f1128e251846aa603496443452ff902620243cc52fd90561f1a97dc14f0a414be601d83faa5ef07e4101818aa5eb029c13f43fb8c1e0fea945c60f0cf20f8404d803b2515240e4a68902a5e707e41018190910f253444352f18de61b9441352ef8476052c093825d0be20b82976c61f0fc61ce2975c905111323ac44452e98bde17c43dc52418c864902973c6190c724b22972c819102a204c128832b04160afa971c6b5079a036c15752e18d6a1a6436c52df905e0f6296ec5b3106e173296dd2c9107a209a96cc3eb0b8216fc21352d78ef21e2c4134193814e09f20c7c18f03f6064a96ac12f09cd0c3e1e5830e87ef00d41fb807d10bf217c47e52b7878e4ada969c03507ed096e11b806f0576096a968c31324814b3e4d788c2a59b268c44852cba4be247a964c7a90f4e1802963c6870d954b1611b825aa48308dc92052c38c361e1433352c18f5616743f6456d833615b295fc6b50db54af62d98227256e173495dc8f512af25644ab52b987960cdc95bc22707b94ad63d281a106d54ace1e787b525631ae441352af8b76168c2e952ad8b7a0f3c3db882683c31c7409782e083bf077c0fc81e0a52b178c94a86a0a55718c402d8412a553098c953c241254b01fc947c8a910bf267442f41138226476430d928ea5470aa4950c0f7058d1e6e3d688268f2f1e6c4058796a53f20fc3f3529d909622aa94dc26f04814a663e086a0a52f241c47d43f387c20fca94ac96d13362572949c6770d394a461f083faa50719e414e869ca50308a40c6527f85fe477293ec3f712df1a8442ac8ff109726344b7460381ee0c7636682c68213074c08480d482274a3c941884b0c4646e4020861f23b6180c2f685eb0bca3b84772927d04820994137911d1ff6018c42a825d04b6452c15c90d305de0bf48be91a9063a4a04015812b0426044c93f52818cf20f8430185ed0bd2004c02182e320ea0d9404d928a916f4a0445b527f8bda17ac015808b05b2063411483b8a4fb212c30f91db0bda179c14b82a1229646a4147836f22fa0bbc86948558bda1794132927e9097188c8dc804107c2180c1fb861f23b649f404b80190c4646e402086030bda179447d89031096215445b88ad0482099488e825b05660aa492b914aa50722b442a89030c4646e40209282a51f4774946c30321a54a2e13f88b710964a2647d83faa50f1d540ac8326a50b045c047528387c2180c1fd491392264a064cd88faa4ff4474159825aa4fb0a5c151914b015a41d293dc9131336229a93cc03b052a49de30b8240a4eb184c01f83faa4e71c6c3db82e2a4e31d540ac8520a4df0f9c37e811f09b522164bb8884913b07dc4a089a3113949b6489899b10d149ae3b8877d104d49a64478959132d499e3d58578812b02b406a4093812a003c04952658eee1e2441346a38c720c64035825c8d3f1a8c2eb869ea4b719dc35048b5815a0acc14648b1a4b622c23f8c5c10d9212aa3f7c7ef10121fc242cc8591169243e4a6890ea4c70acc1635261900e1b6c4d6925f935e25e292ec99b1225241e4258906a4b7266c4b25259933622da92bc67904f924ae0a7821290a3214449549678c5a1042426c84d12cd24264268908a4ab245c4c68928a4a7246c45d525190561b6a927c6f50cd1246e42a891aa49b266c45848b9931a22e2925c95510f7260443d524982a6055c015415582aa054401552478296052401552458f5606a42bc524381b603fa920c06f04b9337e46f89af133d0f6e1e383da989f337c1a3832f0686313a66fd24119be0cc46325241866a0d2c6254b91972249041a68335171149065c88cdf06662e725c8c347065e0d145c8523fa48248fc17c82e72319490617a9240a47f48fc920c2ff05da460a91fd17505e246c291ec345068e281a1fac3e107e948ee019803d00723eca91cc22707b1) (ReplayFast.packedGroup 6 0x506644b88f4a82f037407e54158d66037495e492f925e253c2e75413849e0b6401553e783324f9aa08c8c30db1503e0d181a500554f9e1d093e6a81b21ec44f540b834e4c4aa04c91325214fee35a80db129e2554967887b12fe4b8c9fd80fca80f202c40987eca80b1a84a01c87312e950063a68826a7ff1adc24e47178e2e209a9fec6b7055d4fee14e86d8a7f3213445453f791ea255c2e753f58f6a0e229f9c4dd0af2204c29045918f5616443f653a5875a4e929f8c0db01f94fbe2c393ed905a173295fc95512fe21ec4a792cf01b61ad495f899504d203fa9f5c3ad27854fa60cc93e78f420db29f2c685051524ae2df892aa7c720bc9f0c3db27bf1f249eec97711dd4f6e491895ea7b3213443553d7844e4b9a9bed37d0db14f563498492a6af173c9ab8176a7a7034c0ec53d18d6a4eee41c93baa79f22bc48253cda496173a9e5d2cf10e94f261058188a78f4dec0bb53c581c6127a9e1c2190b0e4b9a9e0c7b70af9065e0cb81ca864f053419353898d664e229dfc0db277b0f6c9c780fca7774e4c9dcd3810db1226644c89aaa76f06843d2836ca76b1cbc3f353b383fa082c0c553b1829a0ca29d7c06325894eb624284fea64b4c942e653ab8c724b129d4c18701254e9e9c783daa74b20bc1ed53a3835215ea9d0c4dd0ae94e7e359849ca73b190c212539b834e0eea9ccc0dd0d6603fc13786daa72f4a743505379845207624d6c7a1135a1ad413a8979259e237c9bc82aea72b117c36ec1b30f6e15ea36bc6dd0fea1b5a9c9c219272320e41ed538f90fa23d29c6c83b07b54e2e35687370fcd4b9e41d92e6a713037424e538790f603fa9c2c61b0cd54e0e4bf86daa70323dc4c2537f909223ea9bed3710b9d4dee44788f4a6f307b41b6537780c2023a9bac6b30db54dce2e6937192ae260a9b7c91f10e94db608b8092a6d715342e953698d6e0ac29b3c63926414d9607f936390fe1b6a44ac87b11294d864288900a6bf1e7c2b5535d81ba215a9a2c6cd05994c963e4931792ee2542973d2e707b54c0606881d8a5df0f64973c8f512ae1732030c05f00c2084a970c85311414b7e30c8666a5a707dc4af52bd81fa1b6443fc87f13094ae600c808aa563186499c52a9819e00aa94cc4170a454a2606e80fea4fb23a44ad5243825e1c7417152398c264a22251c3ed094526d61f0927c936708dc99243f787c20fda4d8c033255126be14e9300935b20ac97049a38c1a4a624d0c3c7257926762de934487f300d41fc499b8f524ac24cac3cd262d26360a692ee931308dc9734987878e4b7a1fdc3e107f526061f092d2832719f40c9456d8b6a15b24b3c3e312cd256641d92b88213010c08448b5847222d21eec3c707b90abe1e682ae88bb0f9422e494d8446490a2e6c5b30b9910361f1840c88270f8c209431187960c42158c3cd056111661f28458861b0f2c186436987920da24a1c3c724710f661e383d887af0f1c1eb43d5878e0f5247cc03f07e913661f384d8881f0f8c207441187c6104220ac3e3082913561f384d489af0f9c26b45698b6a15a224ec5b90939226e47c889a91ef23e447b48e991f223a246ec8f911b9233647c88cc90ff23e443f41f792b207da44bc959112d248e4ac892291d725644a1487d92b221f2447c959111d0036475800c915f23ac457487391d621ca433c8eb10cd214e4a68852927b253449e4871929a21c202ec98100b925fe4c0897e9243260449048c993022322460c981118123464ca88d0926326544984977934626824a0c9a3128123864d188e092bb26bc4ae4857935e215a49fc9af127d24be4d7892e923f26bc48f48df935e237a469c9af11a5258e4bb8988929725dc4a5493b92ee24ea4a4c98d1291245e4c6891690db26344364939933a24e2452c99b114921264cd8848924b266c49248079362201a4b0c9b5100d257e4d9880692bb26b4403470b930e1c2a2f1c95f0bc522964ae85e29147258c2f148a192c2178a0fbc8a303ed227e45081f6913722940fb485b913e07da42bc89b03ed017642d805c801b215c006485390a60032427c84f00192126424800c9123086c2d985cd12a2268c4488199039626843d087c7129e26bc46f82f306d70f241b5436d87920db22b5c5b50ad5145e2db85168a3316dc28c449b8b72126a24fc5b9093d115e1f2845688b70f9422d445587ca115226dc3e709b5172e2d985ca8b9316cc2e4534f84724d3a5c5c22717154cfe1e7933ea4cf16f49335321846e4c8297dc5bf25f54c6e1e7931aa62b034498a52d18c864b429adc22525b94bd641d92b6a5ab19f497a52b58e3a4b5293ac3e124e94abe11692aea4e708ec93952ab87924ad2922c3e3255516762ce9244857f0f4c15f44ab8b8212aa144c23905110a3611c828c851708e414545758b7a15d2235c3ed08d50c961e8832486530f44194432b87a20caa1c5c3cf07150e161e7838487070f3c1c1425d846e097212cc23704b1097e11b825e851f08e414742dd84760b72170c23b05c1139e1f784e684af08dc12b442587d61092292c5bf0a49148e2df85228a4316fc290432787a20c9a172c23b05c90b7e11d82de85c708ec171429184720a42213c3eb084d108e1f58422883f0fac20f442187d6108228ec5bf0a39147e2df851e8ba716ec2e9457d8b7a15f22bcc5bd0af115de2de85768af7)) (q (ReplayFast.packedGroup 6 0x26c439884b29ed3c66aad8e0f2a5a537ca9c95551c1e547c789862d1ae602ec30583c504de014412088a7115a241c92e886508261044785807f043a050406e848b08e612247988f191e4e51ec33b8563014a116aa6fd52d2ab65554305953704de537c4c055379c1e0bbca778d84aa5f5554305925f1c1e3714a9b552d9c1e53bcaad955d1c1e5404aaa860b25223a3c6c68297091636fa747ce0f2a025554305925f2a3e09bca978e8f1b8a0a5ca96555d9c1e5404744829709163cc2aadce0f29de00cc01c80411b3e12146bf5559a9de35faaabc4ed0f31555692f8e0f2a7a3b041778e48aaa718b432955519b3e0144789551b8cee546aaa7c7830cc954ae04d809d1d1254ac78c554d806a4a4442f807eaa97241c47d9290aa8f09c401a890511fa219c426808106824c2aaa2c8b72521550e92c827eaa371b3434e5501879e0f441e9828b2a360a22934c141293a3ea693481729e6f154c1ac4f0b80a2020277bc5f70e7137161e7953d1b8a3aa4aa182ed1e6e53d477b4efd82ba53f26e2d5452a8e0bb41778dc51caa3c2ca8080412a3e3bf2785c0412a3e1f8c77ecf0b1dfa4a44a9794ef1b353716a77954b1f5209bc6e2554b9c920f3c13794f51b35551ea9e8ecb1d82551c1379549a9de3642aa3d4e3079e5424740829329ea3a92aa2d53d05e20c0c70c554385e23aa2301c8ad11522194301554180a2059c040553f87a20f4c7548ec504ae54fc2f78041079e0f4c00c806305223644740826f2a660a5c120553f87a20f4c12c553d879e0f441e9825f85be0b742f8801b04bd54ee04d80c6aa7353bc6cf5537a9de36faa9ad4ef1b1954ce456953192062602a97c0330c5a01441e9890511fa219c301c84d00fe180c329552d85de393aa95c3cf07a654a634780b7052150d6a1a8654aa4f4fe432955258cf2229292fd25f1c1d548e33e8458a51f4a3c12055218b72038c0fb551f87a20f4c321806f04bd497e1e883d324bd54763318790aa3717bc00c825ea9270274a4980caaa330f4c1615517920639eaa8ac09d115a21c406555138c5a1032212c06508495446053867d08b5543e04e80caaa1b045c046550b89220762a7fc3cf07a653faa84c3cf07a64f92a83c71305bd500ea0180caaa0b026c065550390da22aaa80c3cf077553fe0568288a9fb1d641ae54fb8c5a014420954f98c5a4c2a73dc04107e9396e384812509b1383e7078e7b1cb553de1e786a101961eec0db83bca9eb1f8c1dd54f3841a07fc0c554f18dea0b2a707c2ef1c1d39ee1e783d105be1c4c70783031cf553be1e883d329db018c12b54eb8d6a1b62a5bc52d296d53a61d38986a9cf0f243d0895ca9cb088c9de54e3808253861f994dfa79e090238bc71b0e2d1f263d087c8a9bb1cbc39b9308a9b7202c29154438c8e510c22654d981c64ffaa2dc14f03154fbe2c0879f105a086c9f783b328b5519e11280dd28ce173aa6bc04f006a020442f83f4a9ab08840b9888d12a6173aa69c1b30f6e15e2a68c83d0e661e52072c0e501ce00aaa67c087010a00aa9c7d38f07b9533629e9432a9970664a64c7a106d5531e3a9832aa98b20b42c085cca98708b42e954c1907652f2a0bc225282d52fe1fe8504a97b08942e754bb8e86051c18853e9876a09d49f454b98b0e0732a5bc1410e7e145aa5ac6b30db152ce293852f0a5214745d14763a96647943b19236a9671d7c3b391e8a9632e9ca57d3031a5d52b6a558ccd0b062fe2a55c5810b0e2fc29bac64f26e952a6359895ca94f0564292535784424d5aa52c58116c5528e1108176a943527c699852f1745527e294852b1755527639f876a825304b40948212a9372f342948bbca933137428e531183ba4c440d2828ea92f11243365495906608842979356a927161422d5491843e0e9c417834507b1523e1e781a7042552360d38388a91706a4231857a9317262c394544f828e513aa44c39104ea4edaa42c36d290a0f6aa43c36d290b2384477542f815a4e32a05d42f25214e36342828c91830edca0548bf844e4e32153c27507220a9c45f88c1259e23cc15787f507b519be0d3931a8cdb19b42f2866ea907037410b9481a7de492e92580fca8ff051c3a181f711b60c3aa3ec85109b551eea0680fca8f3010c06a547789ba1482a34d469035a0b72a3ac61f0e7151ce027824ca8d30784a3482dea8e31a34147546f826e08540e5546d84364fbaa35c79f0f9150f6a1e81caa8d31c6c2bc5467893a51964908954a8c7068c0ec5461828207daa2fc1590a4551760a78522a8b74c5c3e354598806011aa2bc4e70a09505610e9414a64b20b4992544da89a13744098578a8ab0fbc1f68576a87309d4971943906d9514e38992eca8a3069c0ed52a98b56080c0a5814926f24f4c954544f8e860c3aa26c4dd0aee14842329248a897253c2e6544988ca06c42bd54479056085c34c92bd81824af2a22c1ad0425510e03980fea8834dbc07f543f8a7e148a44ac0ff112a072aa1ec89711cd50ee955943991c22312a1bc2710db522462c38890a533053c94c5435909a178aa19c4dd24e150c6063819790e6241209ac135032d50be32a942d909a23f29e3d3c707b950ae8068263225150a61d4941aa84f23c41ee542591d6066c3cf81f70a1a15aaa11d2cd039950860a6818ca83f25044a8541da71e4bd2a0dc3db039a) (q (ReplayFast.packedGroup 6 0x3932616cbc90e4a2f1a5afcb5f185a2efc2c38bc2985b160c2c28bc8985730bc06586991859303e01d85bf0d9a1314a4982a518564f5c60780c116714ff607193fc985716ec2df8c2b01822d2a0eec1dd27074e0c726552ba9ee14129c1c2f71dd9331e21b94f49853086c5d7cbb90b9907760ee8baf0b7e08242de8cc72706122c24386ab26f23e6c6148d5b0b0630ba9c1ccc703ba1b345d78fa727063e6ca95848508e63cbc7b6860f0cee01041fd88fb120a23fc92e888910961a6c2c0858708b6002c09d8e4caa573e6c7d382091c024de4151952b038a3932a95c5bf17dd30a62df85bd0b02161c614538388de12042448f6d1e5e380401d8d138546524a663ccc703ba1b345d785bb0b7e2d2ca958fa71a2611bc24084890b563db47978e01185600ec06094929a272ebc66385bb0b7e2d2ca958fa70b7a355457c8f9b270602ec24284731e5e3db42ae8f81256a3b0c6898e4d007e04741fd92eba5d604ea689c5c10b7616fc6a680dd0b7a35541968817101e085c2c280fd1abe21ec3f688f3071a0f5468953838b7616fc1049382aa5716ec2df82090916121c9c1ccc51c024de40608c2aa6e314cc688c93911f9331e26281dc994f20e43598223184b4e0c1ee4bbb906e4d6c5dcd3710db5077619685bb0b7e17040ee8cc7198a32fc41b86b30db6261447b92f5194d07765d781dd1f4e0a8c70086d382220b320eec32d0b7616fc10485bd0d26122c2438f9b03ba0e343698d5d1aae160c9bc8c2c8da716ec2df86d7130a23dc3698d1310720f5a369c5bf041216f497a8d110b064de460741dd9f3638042dd85bf040208242e08f0d03ba07246158c25181e30b441d92b70d664e043694baf865a16ec2df85c1175e2ee4a958bbb0d6620dc36d898511ee4bd45ca552b8b7e12f45d15383a70623caa8fc22710761e7c2c083a729d24f769ee87c6a95f1d642dd85bf0a5e52baa0ac90510ce50547855519822e022aa80c31306b153de1f792b4a82b23f4426890510ce23ec483862d1d1e0144329941500fd37b66f6934d1ba153d60328420a9bf20b43e645a79082169ca6154a581120b329f0c82f0f3e4f82a49c6772837183c6db539d80de4e725afcb5f294a2d829c6c8430f311e6e41f879aa60b182426686cd07e64a76a168652a4bf016c1254fc78c7238a27aac2b3258935ce04e8d729e9723841b54f3d852a3faa798c2f106063f1a793c5e109b53c6631b84229e2717dc1474ec586de4c3a760c4d90012104a75dc7ab0ae93ac6159938c9d530a34752c5ef2589048e04e80c681330f9c0918099109106160c2817f04253a861b782e29d1302747444e8f8c5a01442084e898cee1162717c679053a4c12714c31304b9388631794729c3318b432a4e1586260b826ecc755294d372e9b092909b37366c6e58dd905da0bbc7144dd99c320bf47524dcb9c5e366c71083cf1b9653fca7a8e149b9737641778dca9d0320d41ec8e4f93321daa710ce891c320c0c7654e159c2a393c1778ec49c2b185c0209291120a22bc7408e191c2a0a5c7104e8185de3a0414b8e8e9c5f366c75482ef1c5d3a6e10c941a9d130bc41778e549c9304947444e218c2e010409083d104820b9c1328e2106b61e147244e8f8c2e010409083d125222414457824105ee0994750835b0f0a3b02744c70909b5383ea90895e9c1305a4040499991ee2662701c96312e137ae4cc88f707b9379641a83dc9ba7157426d485990b224126e2d24d0495366e6cd95189b7f19e434e4db7a522215434e4d9b8222366c6e54da98b6e13626cdcd9b060638226cdc3cf07a2541a6cac78506b501ee027816700f536460db80d49b1b048413082631b29180e37a8664878b004c00d950c8243383ca9e83c51b1a0484aaa860b1c1e3764245953e878b36343018033078a0484aaa860b1b3636447628ea92a66367e15182409b373634aaa860b24be37147074d8d8c0600cc1e281212aaa182c241848508da12046c88ec51bb23ac475d82a30cee027412088a7115a22ac92e8871109636326c8d53d1c1d35fe33c89a28c07383ca9e86029ae7157422d46038242552470743c582425554707826f29de54f46c84291a53a1a72090c121090a0f1414881212ab655543058e0f2a3e11b42408d7f0482180c45388ad115637ac79e8f4b24ba21c44258d729b1b116c6c2c0cb0b0a496a6bfce0f29de555413782ef1b09180e70794ef078a0a44aad95550c1609043018d8d1afd180e148955b2aaa182c12088a9109a22b4432862d00a2194c366860300fd3636455884b115a21c4453925d0242120423682912ab655543058db71b5235ce92d86772925180e07b83d305910f161e282912ab655543058e0f2a3e0f4c7aa862d29de36fc13780510c0609021e2c48302410a460908e0f2a020a441e282950546120c74d43c59c1e54046e982970906380a148c4850243383c78c8121052255647079501052a54d2148cf190242383ca8082912aaa182c74789808523379414a8e8882433c64aad95550c16383ca8f83c5052201cc1378241114e22b4454890710ca240c42689811ae63c4c6f2955107c618b4785952b082601fc32a821d0282212407c8121024a226c49a94b685233c64aad95550c16383c1e783d107a654bc176825704b253bcaac8d9b003217bc6cf82912522363448288ff0cf2) (ReplayFast.packedGroup 6 0x3e3c09c8e4d02d236f45df8f530a1613ec7cd85bf0402082470081d9038a30627d6c47d1ed935fe41b882d0d352ede02d863108212e162ae8c1a96c70a74a82485b9262216a3dec91307f504e609c8e4c881319dc4948851122e240422d800307f504e65b18f2f02723e6c3de8f8108123db42ae8bb70cee00fc08f83fb11f6241492e89251112116c724813b014e3b0c0db81c71d3254dc78647bd8b7e16f40eec3ef256a3b0c1778e4c827310247b68139013a122470041398272083c1008e4d0f7a3e040ee84f71f1e4e0c0c541dd9afe24145b18f2f1c9a00fc0ee84091eda2edc33b88fb24ba116c3de8f8109a60f9409c8fad0a0615445c28dbd28fa3d4c028800ca8fb16fc2e08421009200323dec5bf0b7a0fbc95a84f10f7a3b0a9c1c1dd0b7e17042858f5325c310cca7a4eed80ca4b626bfcbb716c63cbc616c60f07e52f36444813a96c72f347d68b631f021bf42048f6d185a13d46bf8f9b1c9a24642ae811f28f935fe5b18f8108123db45db867709ea3e6c6b984851c0130b65b18f810272077410782011f1e062c2858bbf1ea52f0e33b855d08a92d8e5e68fad07d22d8a5dfc5bf0b822f0a5dbcbb7092238025dbcfa716ba2f34797803b177e3e6c2df85bd185a3e041f792b51d86393408e81c5176e04ea616cbbf179a3e6c2048f6d0aba133c09c80bb04124de42de8e4d09fe07142a88c1a979b04e40ee820f0b7e08042e084f309f23e047c7818b0a163d4c5e1c065085a10825dfcbbf09f63cba5dfce4d006e1f842788f81023e0fd44828889027606dc0e183c31e192ede4428bb592020fd25c2c139030e0bec7764a0987fa34da4c5c0f7058510262048e4c928b0a746bf489f8bee139a437c86f110a04ea3dec2f31f5910262df85bd07da10247c092b505de3b0a204c40908e63802289c365078110262048e4c88fb16f42e08475816e1a3c23544378e260b8a204c40908e23e9a204c409086e11b47974437806e047c1f392eb25f110260e2846f1f3504e62dd84090afe04e423a8f8f09ea13a427b84371c9a3cbc7c08fad023e1bf493a88fb124a136c3cf82fb0a263db42b6847b08fa251449f8fa71c0223dc4a787bd037e53a42e58b988a27102423a8f8f086e13a47c084f71f5a1bf4726811f09ea3cbc93a88fb124a136c0cd81390f3e497401f83e103ba35f42df85b10b8212242438e011f4e06fc04e87bd1d12123c7a9842f08420124424448f8a2a144c24c849725a5123600c80d488eb149c20481dd0b7e170444f83e909f613bc247848d08ea0ff47268fad170a3e047008fa71eda28241f384d30a1600dc04e86770c1a3d4c20f84210c4e0124970489f8a4e0774407881d113e3eb43c8898b0a52281c2818b638b7e16f495a8ec305e63932504c5bf0b7a134437f8f81256a3b0a4c5c89f1f5a2074293880f0f2204e43dd85bb1859227e797840903ba13c47268f810a163d4c47c88fb0812227c2378f6c913f17042df934d1cee047c797803f07c2227c700809d109201240278421086636f244fc489081110de27a84e909ee39347978f811f5a00fc93a811f25d504e672684371f4e10242bf81dd1afa16ec2d885bd0b8216a42d58bc314122edc5e48b630336086c09c84fb09e213dc7978f811f1e00fc1fd811f0a16143447d80df10ae227c4a78921093e1fd42e640df81be038442441398b7610242d48bc90b562d8c10d85bd1786393421b8fa703ba203c40e8fad0c1a2ed43ac879109ea13a47978f8102720fec268898a976b16ec5e484090afe07742df8bcd29361cfc41985cb12a60bec4c9876c970b16ec2de8bbf03ba203c40e8f8f0f2254d221bc487081316ec10082090b7a3e6c2048b5f03b210dc248c48b1f4d10de20484370b763e6c2de8b5f0402082472681db170a2ed41dd44379f3610dc7cd85bb0b7a10245af82010412076c20483bb09223e9c7268bb5852e0bbc74c836f1d8512462048b5d0c3e124470082951d322ec63428b7d8dde1aba248c40927062d7430f8e4d05de3b0c389953d0e721e1c24884fe8edf0dbc1dd44378b7610dc2c08b7e886f16f45be44099c9a54b43dd8f9b03ba00f43b781b7076e2d743f18fa705de1844761871305c6046c09d8883110a2524480840917621632204cf9b1c9a2d741778ec32a7a3e04389952d0ede0edc171811b0fc63e9c308803d03ba16f42e08733086e2ed45e08f530aba13442048f6c976314a47c784f925223cba5aecb5d1c991dbe726876f16bb0c0c7d6476f9c9a00f4a969383065a3e6c0ee8d7d0b7616c42de85c10e3e1f8c7d382ef0c223b0ca9e8f8107ce047c39984371ea6142c28a8f8f09f23cbc94888fb120a222409d81c103762d745df8bb11782102c419876f1092265c06f81f696bb39341778ec32a7a3e047cd8b5d2a7110de7cd8e4d05de3b0ca9e8f810b7a10dca998f6d2a7f15745d2553d8b7e16f4a7b4b5d9f362d7472682ef1d8654b43f18fa70c2200f40ee85bf0b7a0fb495a8f81023e13442048f532a6610de3998429086d54ce2df85bd0b82107c21085ef003211aa21bc5c10b7e4d3473b85bb1e5e13fc2ac84372a6510261f385bd0b82142c20584091f1e13e4797929111f622944248671012e11aa5aec5bb0b822d742c18bb2aa7315747b6553786de0ee2a9ac529178154ce6de952f84c6535aa96cf0d05fa)))) (q (q (ReplayFast.packedGroup 6 0x356616686ab0785303ea169290832f4a440cb80ca912b085c44a475d8c5e013c134824a8e7b182c94d467b8c160902269c60925211166342828e8273089c41d83dd25762e2a070c1391c76038422c8e3300760364304929111f60f947d3857f090e394c33b85a90b561cf470e953d1c7e00ec06c8609252223ec92e809d1ca619dc22d85651f4e24144398e8907ca35ac33d84d300760364304929111f649747448499120a21cc483809d0b7e16c42098c0f00a201646158217281a03fa39ec8a50e121bfc71f84f11cad19ee15180c688b30364407881d09f6395c27a8e430f221d7c2778bf10a1638fa070c13901c2120471940e19c7600ec06c8609252223f442688fb24ba240c71b81390cf617042df934d1c2602741f28fa71ad616c43ae88a108b21e8c13286550ca620c435988fd109a23ec92686550e7a257c491849f01c2038c1254bc18182330a33dce3701b2083c40785bb0b7e080440e85bd0cf6390c7cd8e33177e062c27d8e570f221d7c6b18d590a562f027cdc0d9013a182401d929111f6497422d875d8cee121c729467b8b8216fc71b934d1c263e9c6b585b1198e362427a8e330cf613dc72b467b8c0e013c134802f013a4a4447d88fd249a4974426824d0496116c22b86550ca61d0407186b50cf61d749ed849e827302ec10082090272391c71d81d91f36395c9c184cf0a094e0e2df85bd1c7e0fbc95a932385e238727d3c5bf0b8218bc3168e13269a38da7cdce5701b2203c2dd881d1f36390c3c8875f1f4e0ff47d6cc210b0635027d3c5bd07fa34ea7cdc60709d638fc37e843b1f4e38dc3168f9a9f4f16fc2e0841f0c4e3e6e48d84830cee394a7c7c5bf0b7a14a41fe8d2c9f0316fc2e0862f0c5a39ac9a68f409edb111c9b64ec18bc2176c76044d389a63d4e2058848998f16fc2e08cc69b7b18246de4f4981ba0894797d3cd01fd246e1f28d7312362282786c5bf0b8218bc3168e65269a3c5a761c06306260acc12b45c784ca19522e2c5bb0b7e16c42de85c11a52350469d8d330932125c2e385c50ac61584288850f25a53a866da826f00a218b430485bb0b824c1407b954c9d3316fc2e08e71269a3d22726c26f1e15392603180909c0316fc2e08e7f269a3d726dec26f0ca9361608b84cc999b111c2ac4bf18b7e0ff46994bb18b7e1704317862d16bb39cc9a68f4e82c31a1435741398176036410082091c8e38ec0ec809d0272394c5ae8bb109e638cc304803b252223ec4828873019607240b08e2c9763391c05d82010412076471f855d0b7616f45f88ccb039252ac71687e319992d767238e3b0176080410481d90272394c5ae829f1c592d7630f87e3052a2ec470b47c38aba39220b0c7e3124a49741e081611c7e15746b98e490cfa38741b78e1682c31f8c30f88170b7e08242de83ef256a13cc388838b1c664bb411c86850c1200ec94887590c021abc47e86270d9a21343284139813a0364302867702c238fc2798e3300764a4447d890511fe4974439884b0271058633b80d90aba35cc48e891924ba22f4428896d1c9238740b08e170546181492d87bb0f8638b4248c36f0779058606c8605053a38bc92d83650f761f0c1de8e2c8273116c151809d1b09036606c84911c022d7414f829505463c3474c8fa70d0a187c3f18b7c81b3393406c8137027103669c18f2f0c2e1244700803b1c9a03640b0929081b303649c18f2f0922380401d8b5d027216ec2de84f109ee3e047c7811f02d24a446de88fb124a135c295850b1a6e10cc7a9416189223e6c72693831e5e380401d890510e655240658e99013a3eb206ccb5d02c23e6c72684911c0203640e18f0d0fca15b60db83c281b305847cd93831e5e1244700803b01b20fd44828873013a032c06280f70ada2d7472684911c020bf417782951e1a3b0c74c8d7d8e263a822b6cb5d09ee3e3c09c8e4d02d236f40ae81dd80264c8a0b0c0d90b7e16f42ae81dd1f0103669c18f2f0922380401d8b5d0b7e16f42e08f6d08fa3a6404d80d91f021c442788e4d09ce3e6c0e2802107ea11ac482868310e63e9c14e80ca81b312447008f6d08fa3a6404d93831e5e00ec1f08b5d027235f42d895511f3613dc7268f8f02ca058408f847b1f4e0fec47d8905109221cc04d803b053a4a2c06580c703421e942b680d9113955462488e0108fa3a649c18f2f00760fd448288731c9a55262488e0127063cbc01d9539838a54d614a9504aa5b0a74a4dd505032e0fea248cb5d29363e3c27b8f9b09da3e042398f6d0aba11cc7b693831e5e2d74a4d8f8f1c9a00fc1fa88fb124a497409c952d028213b47c0811f07c235f42dd85b10b7a136c2f087012a6a037c22d80a509223d4c28c842f126a34dc110889a89232d74a4d8f8f09da3e049c18f2f1c9a00fc27b8f9b07ea23ec492811f09b60f84482952d2a6a102c00687050bb2178409c8d7d0b6202942488d7f91fe212c480894b1afe162c2c482150f7e123a6bfc2211afe123aa9acb5d29363e3c2768f8127063cbc726803f07ea23ec492811f09b6178492e84552a6954b6a96953588e63db2a96d3831e5e2d74a4d8f8f1c9a13dc7cd84ed1f02047c2ae84d708121242a4dd49b09123e6aa4dc5bd0afe149c9c184ff0b7e2d7438884e7003604e472681691b7a010c0ae947d821a022a9c1c48507fa2d742798f8109f2) (ReplayFast.packedGroup 6 0x54f438983131c52095c7bc82e105be17bc154811f00420d941b7846b1d263d9433e80a7178e0d64140815d1176221ca16813a900f243c4564519806255021fcc13b293e1ccc9f78bac8107191c05788071d3214646d3830305fa0bdc1778e011be2020c38987872a7a4adc1f38bb125da2f1c73c8d13115a240c1fc84f91cc9344e73385191b4e00cc137860b0e7a367c14b8ded1cb202b41b7828f05c617bc00d92d8978f0c4c1ad4bb18b7e17049ff480785ee37c428c8da702d209bc3238201041e149c0c5832d100d2dd610b81c5037651ea403c527101e16ec2df881d0b7a2dc45b78b6d16d214a45b987910e3e1ccca8f8b748a3316f42e085190bde17c44038e6700c6182c5d88eff178e10fc78b80411f364a4447d92591a2609b46f8823d05de020c18982df04ae0b841b782a900423a4423581931e81344e4038bc7087e3c5c020860b252223f4426811700964d143294bc7822e201c73380630a3217bc2dd85bd0b82133436686ef011e3d64008802d008601142358ded1e2e344c7a04bb18c8e24d617e80ae90b71f8c3574807886633b2315c2fd1cc114667768e670c8e146405745df8086042c047404b8c8e189c317862d0096369c77680af0c5e18b40258da70c4e399c28cc2ef05ee020ca558df0809709bc025419189ce140a025c62f0c5a012c041864705de02ba025c04b0a4e01cc316862f0c4e083c40785bf040220742e086470a3237c40c8879902de0be43b38bab1c021c4c2ef934d07fa11322efc20f103a399c19492d900360b8228cc04b0a4e01cc316862f041e203c100881d0c8e3e6c0b4818b0a3238043c8875f16e514667cd871305fa18bc316953d256e3e6c08f804b02d200c42ef86270b7e1704315934d25b23b0c28c8e610092006c42e8ded10920b8c04d836f1cb118ae733855f86260b8400d8e288a3318bc316953d256e047c02581690062177c31385bf0b824d3496c8ec31cc2012400d885d10ce2124171890506de0fe472c8f0d014e11e47c0404b8c8e02bc316862f00960c0c70040838b7e17049e6404b8c5a18bc74c95251e1a00d46ba862b0baa17742ef85bf0b6217047d384f709da4a445d892b711f6047c49284d909b615742af8f8108fa020c0b1815f0a3224d444d804b1092027c403408390b618bc3168e9909da4adc27b8bb10bba55247d3811f2a4a3c3401a85d5252223ec49284db0abe1364482886711121e1c6ba862b0b7616c409d8583010619345e3485b8c5e18b474c84ed256e13dc5d885dd2a923e9c08f95251e1a00d42ea929111f6249426d855f09b2241443388890f0e35d431585bb0b6205742a8813b036e020c3268fac8107020c0408217009a012c42d8518aa93191c057862d0c5e0bdc6f855258c8e02bc316862f060613e47004441830e11040228e489aeb16fc2e08d75269a35b2a55c0631c5150b60db940d8e660f0a9ffceff269a39829edc8ff10961a6a9e6ceaf269a397295bc5bf0b8239b49a68f449f37191c0574ec3a5b201240404da78b7e17046d3934d1b1537c62df85c11dae4d3472f4ded8b7e17046f64dcf8dde0b1a6b5c0ad051933b62df85c129e902be0708dcf015e122c729458d86260b7a057c0e11b9e4f3467680af1cae37c406c8fa70c160f9445089030b1a0fcc719458d81c212146e740af99da03643058fa701c2373c2c685e50bce188c71983e1008202bc71d929111f6241492c924d114a22bc6b58e171d860a8471688b51c260994056828f051a0aa41b78e1d05a60922761c60b0482099445a8e129ad7182c14b819304821cf415482651b124ebc70940af8b7a1704057846a99db19dc33c8f9b1c75163606c80e11b9e16fc2de8ec31c7e0fbc95a871109e213cc2738e1d09da38cc00980211c8604449e6860b1c8e0fcc47d92591f4e0f8445293db1c2e1c1c38188fd109a24044a58d6b0b7e080410485b101aa06dc0ed93ff281a194c98582d705ce1b3c36886990eb225742c6873911da14a41db92b719d950361328e1305660b0a9ffc041268a524a9edc29705ae4b52761c0e11b9e036476184851c653b0e76193cd88e638ea761c4890c163e9c1f38041252223ec45287091c3a23f4426925d0b7a391c2ae845b014e385c761865318da1b349c1c4bf05993b0e136826504de38947098ec31b1137c62df85bd0dfa1bfc71f94f71c39375e6eb847d1be14a6e33b88a49ee31814a924d6382e64dec1ec4cc19ee215747c24cbf88da13fa490d42d2615201e748934d1cb110463e0872881c3358c729929b01c211f46b18e9d01b24e0c2e085bf089e35ac7d38e3f197e384c9a68e370cf2026c01c860b0b621044136826f1c4a3624031880708de4f32403c3e724b2229413e870905523874189825688230f9c33c860b0482229c4549259120e2294426827d0e0a1c0432986cf0da2201c46489210562536402a8410997f0f9c33c809b0072182c2df85b10b7a17041328241114e22a492c88a5109a09f438287010ca60aac15686d1100e24849ff8cc109a232fa4d8c04f13614f3672386790072182c2dd85bd10d2229c4b695050e7a1a842c285871b1234dc21f844709fd4e0e94d80e101b20fb42df85bd256a38749c1846d1c654e0e7d380390c160f84948867911f6496445282d71c5d4a6e0708f9b88fa385a74ec2a3052a3a726b1c47101c1)) (q (ReplayFast.packedGroup 6 0x1040b18ddf01c24a4417e890511fa3b44457884d1b3e49e43298ef11d0a1b34699c61f0d0a216a0b1c041091e182423d86470f0e02bc9488905115e0bf417781631856367c6898d9d1b26514c6e14c2b978e37720b1c0410c12020c32380af2522241447e884d10ce23ec483848f0096195432988310a4e1c7c2dd820104120144785841302c652744cb84f712ae07642e7813717b5171624784ed08f637d46158edf0f0e191c2e280e09a27061c1b14c2b8c8e0bdc07045c585de2f1c75a448f8c8e02bc247847b0c8e30ac245826f04da17147784c2b807e182494888fd109a11ec02586550ca61d643668c2b123624f417b82fd178e3b42615c04b0c1200fc94888fd109a19543ac847b05ee0bbc7788bc71d8d246e30f92ed0fc617dc35744978086125a247c647091e02bc3c3847b0b8a246c0ae8362927b0bbc17e8ea69237020c01f8609252224144338e4c8b8b1714057878705de2f1c6c945c58086061c24bc06328f9123e247826d08f609bc6cc804300c6042c04785510115123e304847b0c8e02bc01f9291120a22bc12082fd05ee0bbc14b8ea31d0a3b441b780ad05660a2223dc647015e11ec73c848f090e39ca23dc5c51cda020c48d8e650082182494888fb092e39c42478e7309ee39fc37e847b1cd60f8c025929a88f7020c1f1804b08fa11ec72c8f711cf1123e041891b1cca0104304929111fe212c4828873111223ec492925d0b8a39b46998d6d0b6230ac49e8e6b0aba135c26d85e10e0a116c22a80a5091639e46bf813b0382123c36887bf0d3530ae6998dd1038a2fc4735847d2a6a39625f8c55d1e4e35ca48dc5c51cda125c738804b09f213d473f8e730c0e1bf42428dd108da120c7358e790cee246a4d7c3fd182d171624b8e710b7e16f41f792b51cba13b45f844978106083c40785bb0b7e080440e86470a4e125c4d78e65185617146c5818b02d22e9c5d1850b293e39b42798790985703842428dd0935f191c05780410c12125c0418d6d07c6012c2dd85bf0b62170494888fb120a24044838925111224ec4d78e731a66344c736850b09ae348c697841301be01646ba8137185535d609d93070eca066c10d88572895344e2df85bd07de4ad42788d129a6716fc2de811f023a39b4a7b8e5c9857125c04185bf0c8e30ac2d58c189857149c40785bb103a142c9818e6d09e21e424d7c041010618249488905111223ec4838497009616ec2df8201041216f42bf89af1a5a34bc2098583001201240288c190276362c0ec80d301a2057404649af810616fc2de850b1cda0fbc95a82ef1cb9125e0418527080e16fc2de8647135e39ac1fe8e65089a182424b83ef256a39740209291120a222443980af05e639fc27887111ce6139c009811d003634cc6e8809d038a031409d80f7185534ce2de84970b7e0fbc95a8e5d01060ff473286090c8e01049488527015e0bcc73f871109ce006c08e8407089a00840098905111204346158d91027530ae0ae808a8f47008400980d4892f0ff473286090106012c736850b092e249c42889091202104c2b2c0012521125e0418e6d0a160ff473286090c8e149c4d78e6b1ada012c2df85b11a6637440708037013a4a4408f88fb120a23f427f84d909ae241c439884d0e021e8c2b28413081a016402a84970b5216ac25e84871cf230ac0df81f712be1d9436886509a67020c1fe850b1cca18244d78e6b00960fcc47d890724ba104c760800708b615742448e729a2739745f8c2f31cfd26be237864708e637440708e73127b11f472c846d1cca182401f929108e624146e888732a711716293880f0b7616fc1008209103a16f4323893d1ce6171473584791ba207640e28c19183a306c29485811f5a308c3998790927b020c293880f0b7e207432384fb0f2224f469984ef0a1639b22e2c0831ada16fc10082091ce6171473f89af09e637440ec8e6d038a142c60c45c58a4e203c40e86470e3e1d7c3c885c4935f11e473585bf0b7a13ec739843f09e639b4285855d1a5924f673f875f1ce1243e407881d0c8e0c0c17b82ef121e3cec73f8ef51d9e0c4c220879106b5243e17782f7121e13e47328ed51d5a0c4c3c3818706bd243e17782f705fa020c2de85c1121e26bc7328efb1daa3ab403183131c5254f438982e105be095c2f78f2100420d941b782a908d654047468f1d02ba029c33e828106b622ec3ac893d260d26be04182ef05ee083c40785bf0402207432389af1d4606343cc953d1dbe142c21f8ba3295e34ca4d7c08305de0bf440b820909e613ec5f88713135e3984031831305be095c1598388935f13ec2798083135e344ca808e6c9a2716fc2de850b2a0239cc21f846d1a5a15747354bf18b7e08041048ebf1d6a142c5f88eb308f207646ee81c5087e30625f8c5bf0b7a344a4d7c4fb09e6020c2dd85bf0b7a26bc18983571cda39cc2858d7508f239ac2ae8bf11f1e35526bace730b7e080410481d91ba207145d8c3fd183126be38984fb008a00f42de85c105c20b7c010801b06ca0dbc5d8847908ee11ac1fe85ef011e38a407b8e731cb2374473c81c5135d2ec627d84f3010616fc2de8bb11cda39cc735850b1a27157421f8d2c97631c4c170801b09f601145e387331762042c1fe808e9763080410481d90785243e17782f705fa00f42de85c11dca39c47818eb900c6) (q (ReplayFast.packedGroup 6 0x34f202cc833044224bca5b40558402082402c805509e614d42b48df91ef213ec0ec864701c23e2c0e285bd07fa11b45c28f648ad3015427985690b8a13ec7be45c58106015428584fb0c8e02bc02c80550ad20fc448785c4913b120c7cf45c5841e16fc100818b1b7205a41fe8ba28ad3020c29a80550ad2142c2bf85bf040208242e281d91761171628585bb0b7e16f41fe8d2d0b0634ba2b4c57f0a6a01542798059040208243238df501c207140ec85690a6a191c02a84f31bea03841f8890e8ad3083c100818b1b6205a41fe8b5a8a6b121402a440b823e374a02ac64700aa02ba099c50b1cb502f62dd85c10222133202ac05500b2145423d80bd00c6171402c80830c1200fc94888fd109a23ec92c85bd0b821c4c17b82fd1dca3c0c5e383131c521d6412b82e105be17bca7c82a900420dbc235823d1d26064c7b2405580aa04cc23d80bd00c6171402c80830c1200fc94888ff109623f442689011276241444488fb124a241c38f804b041e16ec10085c1022e024c2669305011e063436686ef002619442058759178e123c177813b1d6a3b1c28584d71d8208f429993ef0d41123e08f811d1d690156099847b017a018c03985c500b2020c304803f2522240449d8905111223ec4838117091e142c29a80550a6e1d643b38569178e22741778eb4913b2f1c0db84f108160084a3c82ef1d7e07146154569841e08040c68edf0116004c205405588f6171401f80830c124a4448288890266142c29a85110a52015229ac13b023604742058eb50e260b8417b83131dbd01562e280590106182401f929111fa21340258651106e04cc05e88fb120e16f410d853503da01544b3849901ba15a42c3858316a21ccc5a745698b9a22744a7893f0ad114d610d80730b6214d42e6894f12aa24fc43d80ff113a066c3ffc56b0ffe215a44ec20f040216f4590818d065a268459d4535843616fc2d885bd0afe07140e385870b0613fc1f792b50a6a2d3c5ba82ef1add14d62de873316a24ef468c448f8106012c2df85bd082614d4299800900aa1d943b3813b0436123c2c184bd18f6193c6ab448f8b7e26842e6895510f603fc59c440b8b7e16f40b2c71109cd04ce23d80bd0b7e16f40ae81330e22139c00980632a3104ce0ae80bd0b8a01640418609007e4a4447e884d11f62494483925908f6012c0998f79023e102c0b2840d0826135c26c8ec10d66001c02a87091d72125c6fc82fd1e0635fc749829504fa09fca1d82b08817057402586510ca61d641aa83631dc9059602c81331ef2047c0ae84ff017a171402c80830c1200fc94888fb24ba11ec1f184971bf211bc2438f651f263a2404e8f528267057405e85c50106182401f929111f611ec24781650a163df424b8df524ba0f8c23784871ec23e14744809d081604cc4244165891e02f42e280590106182401f9291120224ec2dd85bf02ca34bc298889d097a357244ec5bb0b7e193c63e41658c1200fc94888fd109a01cc0b288fb120e012c209805509fe16fc2978651106e17344aa887b01fe22742d581371831227627f84bf0b5616fc09b8b2a891f01641fcc57f09fd02f602c80bd07f215fc27f85bf0b7a0fbc95a848f0a2b0bbc75c448f8b7a16fc1f792b508a305a424743f9817a01641fc84f11f1605a46dc43f9817a0164100820f0316020c2038647089a1714304803f252223f442688fb124a241c2dd85bf08a205a46d8850b023e0fe4697445180b23a8404143f98442101c02585b1103a52cc0b4852b0ca236c46b4840d09b21acc41b87010e0a2574a2540bd80b20804107818b0106101c323844d0b8a182401f9291120a219c44488fb08f6203c2dd85bf103a16f42e08ba3174a2e845d38d8b07f202f408d811f023a3de475a949f0e2638543cc40bd88160f8c2d8813b01be212410d819b08a222746bc8db51ef201f428a80bd28f522762d885110a1635dc44e856887f30804107818b0b762e9c2de8ba50b7e2e8c01f9291120a222438f84f10e22139c7c5811b07f1362e2df85bd0afe160c27f813b0e22046c27345c580b2020c203820f0b7616fc10085bd0c8e3c947cd85c51b4611340c5816917462e945d3850b293e3c8439984f1175a160479545c5921e3e6a02cc647015e13e402c85c51e6a187c17e8efb0fc60bdc1778ed51d5a1e1c6b8c7130e71171602c84f90c1613b479085c508f6020c1f1804b1f36047c01e8d710482229c6c58e8d1b4e37a42398f1d014e36426d3c05909f2012c04183e308f617143058f9b1b163a3401e84ed1e4235c412088a7023e026c6c8c84900a2243c6d14d8b807a13b47908d710482229c23e8f1d0cee229437c87091d5a058c1b782df062635d617b8ed49ae30a8c14b82a11bd23a3477d80ad05660a241b78d1385de3ab22e2c05909f209b476a826f0f0e344c6d1416385fa3bea02cc647015e0bdc23d864702c601643c380af178e0d8c0c3826f091f0bbc6c940598c8e123c6ef80e1006e020c304929111fe212c482887311f649642e2811f1ae2058c23d83e3009616c413782fd1b323b440318d751de20a8c1778ea31afe3a147b8867901364a2ca9d95050e021c1434e827d109206640df86d10d9e036c02c92d29aff0acc1b793af0bde0a2a6bac61f0fc62df42f786830d0a4b1476d8e85055235b614a819282c7123c304804b0c8e) (ReplayFast.packedGroup 6 0x2a1419d89ec86732b2c19c8a94a33b208c410881b0656084c8ce9428aa6b0e64674519d904620840939534a1fb43f4177919cab7314bc56c55b7906a0f62adac71305c156ce41988351a3550ee41a943a81cf039c03852a780664a9aad8c4e10a4156be113821b04422d62ad6ce5b294152c631d841ea9435284a584ce1828204fc670557baafa55ea91ed23d15960d344f84c09871e0e941d38c08ab572e6410a8c109ac705046b155a995c62b742948ad4ab4f14a468155a58e6e2ce2055c60f2a9902a605580a90425568e344828cab4302cc109545d8a8a5172698cd450a5234c2acfc4cf29a556761f783e909f9566e2c98574ab33337c3e4557f8b2e55fa9e9c13f0e824f4a542c9f106822a12acbc57f0a09565652e8a5b0c015476406881b0a9e5472ac9c6330cd14c0e1a39302ab2317c42fb86caa91704dc1d2821507b223c447a888d112e522a7d4c13f0e823ea25f3c3a5071e2f9aac7c1af0519562eac5832a9c9f0d4ca4887251c9d56361019266ab17080c1c555898cfe1abaac3c5ab03bd561611b823b0649522ea458172ab0718cc333543d9cee0e840cc943ca54b00cc952873caaf3105cabc4bb18d8a2ec226fc53f09bd234647888d1060956061d98be8aaff138c6ee4d63843e04dc1d28d6282af148428e8157084555f61f783eb0a3927a64f389e90c0129be5368a6f0c0129a65328a690c0155ee924852289bf137c97d55798a76137c28e45c98e4a20cc2e4557784362c9aabac5990af550fe0a7943eaae7053c29f94768b9317244a98951132625dc3b587f9261955c61db87e8aadf02c414648998f3e066c3e38899039555b63d08368a60b0d4c982556b868e0d345bb5569875a2fca7d4cfa90ed50a2e1b7828aaacf20cc2e7556582b20caa9a1d3430b992cc6110821d1661558e4198c8c98ff14ac63f54df92ee537aab0c1f90af103ae11580eaaabf080c195555d827e37e2aadc3a324694bbe41d92ee932325dc4c85559906e173aaaac54d2aa316842e95549875e304aaa0c52f1a1554e620b86caaa6b04ac1095303874a4c0a20ac63108295496019873d00a24a92a90c159065137166e288a6aa33006c0465505806600e47e1536b8b3e4daaa81c3b70fd9497e318925e99a333446645501825650a2a77c219299f0eb44c34941928223baa65c5ab26f152e601c94b32a75032601c80c92967540c12054ab8f1e19b20b8c13702e13cc67988fd105de3fca93dd27b08b5529e01e8240a55f14e4957549f89e249c20bcc4dd29a505d60bc81e502e9522e0f581ca912320b4448547f8b56124aa3ec7930ab151965cd834d1a41517e035825ca74b02ac9d254538b321f9aa25c06f25894d560359354a88b013caa648b18c5e1d744588652a8770f644cc876ca85b06cc0d483c0a8530dc4171489391a2224a9ffc2210a5e1d0409f883327fd504e2c984dd09f94ffe2e7895327a7223446b89931bf205cc179876aa79b20a4392876aa77f1d0409f92d2a65720cc110852f0b9d1236007848c992b4cac64a832f19594ef61a28c3a96f72dfc2948b7a99a314bc2968cc499932e0c668852b19914e960e780d4a71721541fd53558632097291ac22724694d461ba828ea60b087c98253378a9a4aba995c335068e324a982c52f24694c0e5c592bb128548d641d93f712851d863b092348ba3111c2e884cc819b04a427340c9819a000c06452f98872019478c52e78892024a42fc85f13014b6699b85ce99434b641d3838f19414b6664b839b195d30e661d8c49072a30e295bc315256b049c17052a998ce0e7c628529d80ca108a94dcc8f0756318a934d29d2521216673288590eb948e663383b517a53e9e00c828c9f2717a42f283131c52006c1724f8f87c248e27c0c60928153d6629692689eab16dca3f4f538476504a79ac29d2655128e34384a2936b183c4da44118c1a104203dc26700f53c9e10d94b89e4b07ec95449ad873e26b2786c223277d22461cd8890936753bc4d94da78c66369a6b7c12b1add27ee10d89fa9ddb042ca3c40598a5201626cfc0391b3d216e30f885a9d8718249aa479b879e1e6a760c03b25213a86307925a9d330f34a904e938b564f4a748c5a927153a3611292e69cc30a747304d578eaa355a73cc3a927251cf6019873c9c4309a47104e778742532a738c59b291539b610c93a49cd70f8497c49439076250a2cec5bd0b3911ee23d8e769ccf0eec1e181a70715399630489809cc3026c92b4e5d8c264a4272dc75528bd396630d878308964cf2726c6330c6a209a700c6391ea9377e2cb8dde9bf31d041874ded8b9a519424f4ddf89ba37760d485789ba708a40c54dd180da10826dac20303f607626d3c67f0c3218026c8c0690425126e06e849a9b170bf417690c09aff35fc8d18303218535fe17882ef220935e698f825d02964d426b7c209040e35a638b82e281d7170407582129aaf529c0ac84ed0a4527ee2c185ca93f327e44fd860096370864111821f1635171629485c49a3325244944c2b85a20c125d8c6c10c012e1610d883b2851268641d89a096eb1a6441586d896a30374359849e969f1b342664b3b815a0a3a59cc80d102a1f9a595c83d0f212676117899d299e16f4a224b218d662eea497c21b0395243e11294c48b8b20cca4e45699eea11f474f45358b7616f469b8c1b0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x551e317804f11f6551cb45d24d28e55a262a39654a5df089c977568787a21d2c413568380de5a0ab42c65f0cb61802b41c64308455a063a88522a8e30ddca38567f8bde179c335567d8e2e0b7ab3dcbd500f22d6a38ac7190e2a209a66fc44b27510db666f836c8e1b1c3c3868826a93b088c41a949d07b959e610b83b501820732b3bc7ad071559d6111967387560f6a95ec217257959c6111839107b54da62a994d09dcb038c9b44ee19dca3b84109566f90764fdab36c8f512ae52f2b35c6190cc959a641c93f7844e4fdab33c7470e8a18029c7c223271d599611180dd10721acc9b253b186ae4ec2b31c7490a7a1e42331c663271959861118079271f4e3c07f565d8cba5972b2fc837297937ae41983471bd61712b2ec6612591596e41e87e6acb310ccb16565786a64bd26cdc1d90176366ab2ac7490a45594e65183511975594620f94b12c9f18fc413564d9c9a1992b25d2f703b1592642285550ba5591e11b82beac8b1304b21c4c305990596283816509fd59060348420ac7f088c1ed563da71e03f2b1dc14d031126664cc83d6ac7358d4b1bcca3074e32f2b1ac3a307623432b19c3ef09fd4e9e359960282034e9c080563194b62974015562f8bca17bc357562d80ca023ab15c3a7105e4f74a4848e98d021aba0f2c1e503c623a2ae5c8f111da235c46f95cb061d58a63998792ac4f16b43f754858e662caa470c65f0cb64b22462c14d06c5079e1c8827510721ad446282af03ce07b4a4248c5918a4b3c47088ed06da078c9c8562580aa03629dcc83927720f5a990c63900c6110c02284f926423924047814d045e0632b0ac637087219a2afbc6190bde1a0496b8666985320dc614518f823e04748c7554f8c66553a5e8c39517a1578e1f5962498a32f4c63383a118a156ce018929080f700c403d4b27843a2c9aabfc8312b6555761a0955caaab08c4aaa53c58d6e4f126cfc6111b3d54863d7957e89bf1d3426f544d8eaa5482a25c643289539c63d98e708cdf0edc33754258b6a5092899d4552899339636486bd0589335eaf19558867f5854672833f06a2335a69cd1d904ca4472672cce5066e342a36fc6df2bed334669f8d390b06307a664c26d04c244ca5bdccc919a22deab12c63b0c01172e41985caa24b09948925623a23e09948ef543ba0a250eab10c6330c3a19a2b0fc60113d229a42958a60a0a70a8c14b9052a0a30a8482855e7abce427a828c2a3052e4142b0ec17b0425586e6448c7d0a5a2dc2365c6330d954dee9bd83d4894f18ec253929c9fd3018c7f44579840615e24a4c94911fd586610c95d09fb73f6c1378263226918f631e82588dab1b54aea5617a22a098c7fa5373906e4dcc36c561598b631cc19d8c4cac27316c639835316d531fe63f8b730a522db263fc52f18fd5746ae895d4a0834104af456119946268465b560f98b62684637560d853e417ab05d60b04d609847ef560ba002098c8915609a0f60a548a75041854641027ecd01f04ca3f62af4c2a32bd14106131904099df33bc89c8263204d33be13782651fbd30166028ceeac0f098c89946d5a7021b52b02cc5b187a0ea45ea5603a72257469c095d0aa47029ca915601980e32aaaffd085052a45527dbc2931f6d3f6e7ed8265204557f6131904aabf709ac13191249f833ed414a8fd29f6b3ed41328fc09fbb240473d4fd5a2423f5413682611fb93f567ea8ffea24309ac13782632241485e30586110c2e485a7f4c63d25893f561328fd487ef01441fb4fd39fd209947e955f9abf2403c1328fd6abf3098c137912aabef18ccafac6190cd157ce7fd82632239577e1c995de975f20dc5d755f198e631bc2948c6aabdf321c9978c62abdb316c91a8c6eabd731cc637852f16d5443e1378263221d57a614b8fb6a0830a5c82055e7852a45ca79ecf3d1f854b1e25392c6a3e7457c14991f2abcb0a4c902539785464e5aa02c679053a026ca0280c699df33bc60855e1852e3f8aad5c297228554d6af0953518152d865b095aaabc720dc5dc4cef99de0e7465455e1abc20ea41c98c98abc32fac1c88c00abbf066474d55af854647927d4c3411f5156aead795aaabbb0a8c843543ba1120a548ad4c9f8e7e50ea603cc9f17ea0e4460355db903618ec0ab94b0abb3089c10f8ba6950b089c10f89fe86732a1419c492f8336160c49755d78c1652e2aeac83907b950a630b94e2950b50a41a98a84a7ef4fdc97a537d906e4df2ae9c52f1a0d3276113883b0b9e4aec45f4c05993a30141c88bf28dab20e436a558f82d2432264fc3a90726327a64ec3a907263272a5cc29529714c6e99f958f2635574641c86d8ab9f30742978b5aa7cf32dc2978b7896c356bc10f821916c149f6a36927d27cd0ce619c8a06aa7318eca9c52d9906614a496c85c49e97080c10580b9248d23a67a58df887930f243a0833505a2258446e88e92b9b37e4ae5c1eb06d54c5e0d49378a61b4c5c98655c9a4863762ae3c05b0499358e2968d629e973d2c46a5599ab324f9aae2c39907363052ae1c88912d5570646488d8a9d31c944148223068e53a4a4ec999293956fe2a0818ca6d708c49b54b27843e08545935175a1920bbc8ba5299844e173a2a2c5452531105602d8414ab7b010c046528fa51e02020c8c593032155e640d9579176156ee92184fea76b205440693b4a853) (ReplayFast.packedGroup 6 0x6b4272857696470ae49624ac58c2e3b02558c2b31d4a22d2533c82f0336161474d498f81ba51045a8498787264e4c0cc9486925b58bc96f48e384b2095c2f78fa680bb0e6c02e48d9851202c4ad048cf86a24bd245ec83727f6597a451c29320bd227630b860b2375213e2f985eb0ccd1da611c96468e17414c8af8295211518a61e985e3858a1314161436989424be20f9c6110522367a0f5c7832709079610f8223164503ee0a683d1104e0cac1bf8d6e815719e435040a58b7e170421596d28143029405084851e55028605280a10c2e02ac6dc80fb0d9a07944c094e311fe098c4258e730dd63e7c6df869d1d2e19c445a41e581f61b340558db90c2e028406c81f30096549c39e40fb815636e430b80a129c607cc131826b1ce63ba431c92c303d502ae30b8041014202ac0f994e0815702942dd85c1021a112438540a5814a36e405581f30892028405581f301f63cac0528db90c2e045c2dd85c1099a1b347958dfd0dd23e7c2498e6b08fa23fc74b884b1b7d03ee05581f30dea02ac0f985c1014a36e422185bb1b0902ae0558f2b01f611b47b440fb81563cac07d8611113903ee6fe809d014a36e40558f2b0072028412088ad115621c442581e501f60c0c7d141e5813a16ec2e080e10886031c07b8483099a546c7cf40fb914e24944568bbf1e9e0f8c27984f91efa3e2c2858e4703ca214c26c804900b61c24b128e731d7e18e47149320815737f401c80a10c2e5382052cdfd007202840528fa30c2a02ac7b480fb048222b4481846d25223caa07dc0fb08da3caa07dc47d1d2e026c30a8039014203ec16ad431130103ee2e085bf04c639cc9a68f4f07c600e4050847d1d2e026c30a836901f611c44c08f9f11f619e44da9259109209fc181949b05aa50f2055c0a51f4618546fe80390142113c04e80ab03e6098c73986390bc63cac4c0890510e6031c06580f7036e0bfc7838d590925178e30e843d249d02ae04e83e506d200e405085bb0b8209042f188a7115a3cac424887103ca038406380f7015502961b480a48bc70284a1443698b7e1704027805116b902966fe85e31ed211f474b809b014a3cac2798f7d07ce0da22f1cdfd07ca02740528f2b06d30da40f28e4686d300e405085bb0b82214c42788ad10da1cf406380f701b202ae37a843d099902960508617119e538a050c1eb0bc63cac1f080410c2e1da46dc88a31ed20da40508dfd0c52038404e81e5130222f49bf40a186d2228c7b487691b72178c795861700820f840f58d7b0b6202ec2458f9f130223ec4828867117a236404080ab043a391c0f2815f10920294050947a91b31da46dc81eb119f098c13596251ce63ba431c86f5258522f6024804f2c4a380473948a388fa3a5c14b82951f3e11fc6fe47698b821da47a785bf25c11da60f587692c4a0364132804b0bc63cac30b8e7b11f623f4926884d24be194c15486cd1107045c1634769889216ec2e086291bfa0434385c6f5099918a60f5861b05460a5414f8f9f1d2e3c1c3f186e902c1178e2428dfd054622721b4ce97052e0a541b443c9897e19a21b4cdfd09163e7a186c6190dd61aba0f2c11f023a07920f9c0d904ca58940f5cfa30606391a0f2cebf2a7a3df20cfc60b04de1cf49fc8e18833b3714120405d866a0b443a087a110521c94ae595cd03ca233c4c7899f130e30ac9e687690f8a00f430281f311c639dc955836b06d207b40f581ef033a067c33c82971bf20f2446c88dd0d9e18a4186826f04ca017409d888310961a7202ec52f0a5a228c02e890d1212214438585e291472ac4533405d80ba24b4451870b89ae1c2a02ec8bd001a09f402e86b708192ac655884c715890c3601e9527048107ce39287a110520b4419a95cd133e1f143e38741131e1da430288cf18564f34293803d2b9607944c383070eb2235c186955d1bf20994317813d03e6050c1e486cf2b8631841ad8b6904620632ae1c5870276570c32941e5866a0b440f255cd91a6237cae655518a965542b6dc7490a395b6637a8798adaf1cd43968600adab0f4c3638826ada718dc20f56cb83625b2a341c7af0d0615eab68c4dd0aed2f065e08b4888d31ebc30084690af5377638787111bb95b3e0d987b7070d5b3631b8424a4ab4954b51468387da187c34156cb835a00aaacdc4632b355b2635e9592a7bf4f7c1ec53c183664f023d7c7af0f661802b63c5431aa55b163098ec0ad87184c9b056c18c6a1d3430056bf8566512a001c5b90b6a000ab5ec1c512325aee4a5858a8d071a0c30044e989d23e72a04c03b28125a8ab5cc6e1104d35562dc85b5014e19f422e44178b7216d42db85b31aaa105c6a756b78b6e16cc67f8cc5073e357ab5ac00b01855a66b5396992d595ace42187490f21201e40395129f1f544c4838f8e8007242c483891711f6115c0019290ad4716e42da96a28e431c8445256b185520b1a9b0d29126c25abe37e85b50b6e135268cc5b50b6e1bf4b568d1909a95ab62da85b32d595aae2da85b70dfa5aac1fd56ad8f821622b55d36109a95aa649d890cad4f16e42da867708a9544e2dc85b72a255a9649d8532ad47027422b56a1807e0fd4b4fd3612d355a760e2858aad3716d42db811f09ad5a6692e8946ad2f241ca7d569583f6147ab49c051081d5a4692c80a304fe0674424568f8cee116ab46c02f00fd)) (q (ReplayFast.packedGroup 6 0x149c1f483ef060a243c49f87e50a0524fe2fe85eb07d20fbcad843058a4e17f42f583050eb24cc43f2873891ab454414a907c91a30fb41f7934711262a849e08af6912708640cd81ca860b24fc19685270bfa17ac998871f0fca1ce4449830511aa0e3437d88d115ee2c24546944f11a623b44a194ef1606168c51348d5927e149c998871f0fca17f42f5873911260c14196838d0df628544d28aff11aa513a4d2c57f2a3e156c4d289ab11ae23dca2794ef15f2168c5114a158afe2a64a8f855b152226ac2d188f729de285246ac57f11aa234c4bb88ed1286156c58885a3146a08641ea455b8f3e20bc3e34305865a0e342bf93490df6234484883050b46424c2ad8a0b0a562c42849c9fd0a562c0a468c3ed07de4f042cb83bc8ab715fc2ad951f0f3e0c14b1585a31401224e29393310bfa17ac3f287390e3e0cb41c6857f00520fb41f782e105c60d5c9e086fb0b560c164688a3514162c2409b819b060a224ca3748d1a1261e7c51389fd026e2344a775093905e58ac3e389e1135623dca7750918bfa17ac2fc85f313f22bdc57f879f2c5524fe29385fd005216ac49f82e121222bf4a0f83c2a12342443f283c2a12317f401482e306de0d941f483ed07de4514848850b244a424c8b690bd242942461f483eb07da48748489213217a45928a2c3e907d60fb48a4861505f2470483791452366027476082950cfa550c47d51498a160be41f483ed07de47148399149236e42f604e82950cfa09fc45bc8b71cf524fe85e8527127d42fe10b943c927f4cc43f28aff0e3e24fa85ec3eb07de42f417b91790a1645ea85ec3eb07de42fc28590bc927f16ac2cf859314462be49f78af68fff24fc2db850b0a221ffab38c3eb07de271ab24c0c11d35591e160808eac67082441347c38082185c3e15629854641d2ae3d5c726ad1f0e6e587c2ac37045cafec6ef0599573608582ccab971d2c19255c9834e0e0aae3c117264d5716434925d1ae5570e160934aab631ce428155a1a2fa0bc48ee5273a4e615d2acec3a50df5559608b9356852300cc308829104814d5e9ab8a5d948608f452e55278c1e2602a41c6b50d662bcca928a8090bf217c0405455902620243ca5365944239b457a4bb9906e597c3598bb8a6af0fac1f4844d0dea4e0a97ec55d2a2149f631895c6956700942fc828d11811bee559864b0df60b22925c22501f9391e112924b0b99192e3258ab3897e2aca700ce471c013ede41880dd0d66193c9b24f35863609722a0c3eb07de16cc2db85b915da27dc5738541138d2b3e0a0852b26ad2b2e13795fc958f20dc0cd813726852b065488dd915f12af634c87c8956f2adc587883716252ade418883316192a761f49632947f3edc7dd4a1b87da0fbc75d49f18d664df24e3c14f0a3d150e2a1890f8e9255f2427c95510f6505a325c64b0df712f4559469784625922325ca3f2a4a2adc56389c7109e2b3c325890f2ac9192e55984bb13e2271c559884f159e2b1ca928ab701ba0aa41f483eb158208943258abd298a16042a88955164221eca21464b844a1acc1f483ed0c96515450d94830b0e02ec9ea93728c970fbc1f693c1153a1e84112882b0d6616e41ef857f0b3617349b98b211436253c4a886970c96520c1d0927d29ce25dc79a86fb25f9213ea938ac7138e549455b83e907d62b2c4f88ab32aaa2b042a8844d0c8e213c590857f2b395556420955495972b1ca928ab70d6603745659565958212ec5595527958e271ca928ab70d66037400f801700e6023cab28acf2a4e2b2e112883701fe21ec43e89551306597c9ad86db0a4e15fc3278acb2b3b1cccace559f87da0fbc3d585990ae9559e2cd9454aacb01cc56395252aca2adaa92c6c92a495596487952789762b02487c0dd044a03fc43d895526b6243ca36857f157a515450d552587d60fb407984aaa983080c0fd81da93e3271c4f88079147d4aee41d94c1257659c2a2ac1a928a9546ea0b93cb27f91fc607987f0a9c708a40ed54e1886e490c0959266a8430d5ca1054df8452523aa67c3a12b3150b6a16837925d122465ea889118a54d0e10d85832685526e1ca87c8a5f714fc97d53258b0e086c9925487907a58a2a20c0b508d5109631f87490849312e1a28333189544ce2c99132a863161ca6783ad29be23ba340c67f0d02209a860d0fb05e24302903c2f905ea481aa0fc74b29a1500641e87989def179c77b537f825e49c25c7cb8f06664dfa9fdc153249d4fe63a495b0a763206c4068798a7271cac39886008ec31d849195385901614829bfc32f173503b61e980ed016a084a63fcc7f2c352e3e5c7834519b94c862f7846aa5c31d2c195524f8e9214828afc6090c5e49a2845c159084d417ea9192530325414e92192869f4f053c3a485470a413e8e10d85830b993e7e94b8e7a9f175b5cb314f7d844a559a7b4c14d28bd3d3e61e8b3500f22de2795c7552ac924864908e649e0f1284b414ee9816e1a3c146490dad4a243275fc2631b3d3a9637a866c9d2f006400892849ce712842114e4785e20bfc18190ba9c03380417782fd2319380687682ed218d37f6acf85169b8b1d2c9d8410184460ea406081009b7357249434d858436160c96e941f0ad535ee13795249ab31ccc3f34c09981257145ff4c2b92063b025aec5f10bd219aa272c5bf28010b9638b82e4835b) (q (ReplayFast.packedGroup 6 0x243c518856b2ace2c3c58385811715243e06f83e907de565ca45456b87d20fbc2b5850491d720bc06f88eb121e26649e6490f8bfa17ac2fc85f307d60fbc39f874113f237644f648eb8e4a20bc06f83e907de393c3fc95972c551f261a4834b140d156e1ef86fb0bfa17ac39c88eb0ab6164c3e4455b8bfa17ac39c83e907de565c06f932f161e2c0c40283470e4a156c4c893cc91d70fa41f7854d0b3e13f244cc82d2cda59d2449c53f2ce120161f583ef0e7e1d0456047ff81ba036c40247c987d20fbc282457d8d6e383a2b3c583043620b444c454181764f5229bc4bb15c5037e06f85271539037e24480de8a1b08a40eb84db84060632187c5371a220fd20e6c82f271d037e0e684bd061e136c29581cd0b3e16dc28480df059e56a44fa93490b5216ac2c98a8715ca287456b83cb028e20b40cd821b096213147d18ad30a82272a26dc59f15ba12f40e6c59f0ace136c0e68add0b3e159c26d81cd097e12b44ea8aed0afa167c44980dd11a217f42f585f90be6511c5344305878e0f343258a7c839b167c18780df059e15fc29383e907d6073422684bf095a01cc3ff822526b625544ad887b11ee03fc06e80db0a1a16a42d593650c95073641b852b0b6e1424ad489f5269216a42d58593150e2b9450e8ad707961d0ca36821b0f3e253c18281cd12b9159e2cf830f0b6e037c1678b0d0a5214ac5898a0515be16a42d5859326922c5c5178b051526066c1e58147043612fc256946d13b22bc42a0d35d129d136e2cf86470a82159c487897b12ee121c475859f14fa037c16785fd0bd600942fc85f314d20a343e4943b127e2c4426d931b073a2a9a49fc3b5135a28acae48aa68f9315fc1f683ef071a16a4588869928d61f2458193c1154d243e46886db11d720ac2bec5a91621159e2cf8541061e17ac2f98567079227522b3c64b10720f1ca928aed11a2191c2db852707da0fbc07b8223194e037426686db2cca0cb4224898312f205bc4918a0116a24e7c979850f0a22498442b879d0ace15f458148d18d661ad4402caed2a4a29f22a0c647061e037c167857f0a821ffc112935b129e2eec35a8b21100a1434a9285ab144120162bf8c290d6a073428695250b262ba2286ca79095a29da0e6c6b50d6220143fd85b70afe149c1f583ed03363614286885701ae12ac2d48af514f2073432547ff8a5614a42db89b71396276c9a485a90b56164c4e089df137627441e587430f3e0c1425689cc860b20dc35983048a8317ac2f983c8861f149c187890f2ce215042cf87ff151a14bc449c5ab14551ffe2d58a308a830fac293957d10360fb41f7851f041612ac10188130afa26941e5873b2ce2243c2d4859f0a821ffc25e8ab711262c3c5838b191626520c2d9879f060b0c144af4893842a0fac1f684ab079614bc1a08b0315da2c3458885b503361acc3cf93bf12ba038c47689ab14f91ffe56e852f15c515065008a0713fa27dc2a08a0b13ea20cc3cf84bd1f462814a54894e8ad7168c518430f8df61ffc57e856b144615fc29385a915fe0eb42cf859315f20c3c57b47ff8ad6288c06f857f0df61ffc2d48afe8fff0b3c2fe85eb0bf217cc1d687ff15124d244fc81372922506446847ff905e0eb41f683ef05a20cbc55094ef278223d44778af7112e25dc3cf889305e61f1a2b5c57f0b5a168c57f8af90df60e9c9eb40df81be15ac2d585a9146915ae06f859f07be15fc2d58a2b27ae1bea26dc5af14550f7e1d386fa861f20cc1f483ef0a062bfc3cf871f0f8e26a4182c9571f45072e3258a7a81bf167c187857f0a4e0fb41f780df03962be457b93c10b2a2a8457f87a11cee20b41d088df133e4cc438f87c68397037c18283eb07de072c2b583df0a160bf481a43df85fa40da0e5d59d07d60fbc50a809d039600ec1fa88fb24ba249422d968f0bc20f7c24391fe87bf142c26d811f21bd072e1f483eb07de47b428591ea81bf0c3c182857f01be072c57c8aed0df624fc2588b0d0432549453e83cd033620e41ed83df01b612cc4ea41cb8df615fc0e5456b87d60fbc83f850b21050f7e2da83eb07de23d447681f70ffe14348fb40df861e0c142bf85a901be072c37d41cd875a20ec10d85cd12a24cc44bb871f0ab5072e1d293d681bf066c1ef83e907d62be4588879f0df60f1c10c83ad142a289c44b88eb284a072c0e6856b093200dc08f91eb01be2a0647d8ac4944f23d4736493f8bfa17ac2fc85f3127d28561f583ed07de47d428591f8861f149c1f583ed07de3764abe851f121e59c439d8813103604f4101820b0afa12ac19c89a5061e236c46988ed142a281c5838af3144e28c410a819b1d322a0432594ef0b522c62513c527121e0fac1f7851f07da55f410188130afa2c1cb388a070e7604f44d2830f11b6255c51385a5161d289e11085ad298a2c6250ac3eb07de3764293890f2ce20ce450a852f144e2a362d589e0944f149cb38852f07d60fbc28f820b07da55f440d84ab13ee080c409857d13fa1cec09e89a5061e234c47688db0436066c74c89ab13d528562cf85272afa1cec1f583ef1bb2243cb38851f067204f44d2830f11a623b446d820b07da206c2558203102615f45008b0315da16ac5158215033626ac74c8a7c9357379432549a58a4e0fac1f79671121e37644f68a950a5e167c5484943ab6e24fe1d48a68860b) (ReplayFast.packedGroup 6 0x8dc402904504ca421a402c23704720a54885826522b11ffe05d95de82eb04dc03c81748fe712f453a47cd8476483417891868f9720ac55e430583660c123e4c6c3057d1ede41a938e8ed71f343f987ca8e870b641c546fb8a364e72331c0170a9e1ccc409965d1655192e3468d6a8bfb089c2fcc6b3004917ce29e96548bd70acc16245c78ee61dfc41345c58bb64f6a2b5cd43183a161469b455b8c5e182c2e344c9807e13222aac81b101a1e422a4c7470c89150e01f811f09934bac94843ef808a023a1f6c82f27ba0f5a1f5c58713410fa600b87b10f6a5a121c7c3c307050db601a89b48623086c10c821716790c1611d82390f6e0e2a06fc4dd1f4d009641c8c24802f1bec2ad8017004a153c2a48017802e1b34ab282cc8113045c166401fa3b60a5c8a54017811212f404483050ad6155400f83e9004a005c37d80df011e4d5c2ad854281bf12e416084cb01be156c54840df8622091406f43118ab629f206fc55b14fa0db401280df07d60fbc5768ee5118e223446b94bb15f23e9c3a48525140204f410f817681132b7c18289d907d22a4c2b5855506da037c1f6808909922bec5028b0d0e86051ca51888b111a234c478838f06210c1607b83050b4312f4166438f848a29fc4ac864a860b155437d8017003e03dc0479357004a0e3c182456b948612f45274555804a01cc9ab85530aa9156e1b680df2cdd15560399357004a153c2aa84c515bd15562aa89f487d30fa452e4555939601e45214549860a00921f4c02507d2153cae345438a96275229bd5e120010fa6012874b003e005c1ab8dc507d214dc9ab86632b86023a1f4c3e9294a2b7a2a0c74b26d114de2a98024846720f4119955087d314dc012438f9396088c06f883b0b9e0f7c4aa8ad310f654944a68a7686db0db41c783e90976009400f801713ea023c2aa935687d30e3c1b68025003e005c1f489f5011e14de2a9935687d312f401283e90aae52949ab43e986da037c4f28a01136e2814b2f8225106e255495f897f13d654944fb83df0d6650da1c7c6fb071e0d0c521438f81120db41a189e486db0e3c1b686fa871f0fa408b815d264e0e3a1f6c54300490e3e1c783e9804a153c9ab43df81ba3cba1c7ca43071e0b1c9a5801f002e0574046832d07b31bd47ea438f8c960db61a78a42868357a479e4339902a1faa182c54b15b90c063a5832883c700d442f402983c60db2012c6fb004a17f42f585f90be600a41d18a6e805300941808029161d0c060128536805300a406f923d2469072e09b892e80531bec01285fd0bd617e42f98a6f01be00941ef9555161e20ec94c895b11ee089c1d183da804b037c012830100520c1444983390aa202249ab89cf00e608947be8a4712aa256c43d88f701fe233c06d81ca86730094182889315a90c161f583ef060a376418080291066037c37d833927ed0c161808029004a0f7c2fe85eb0bf217cc4fc830506824d5c2ac8afb044220cc995895510f625fc1f483ed0b5212fc25689cf15ce037407e854129690d0618083df07d20fbc666895e860b0c1400f8017097a5432182c30126ae12f42ac4301804a0f7c42085a106020c142a48ad4860b168454e430187d60fbc29c96950ba500a601283df01be0fac1f7880515f237644498a9114020d04180838f156e2c34468802914560c1444789970eda193c52543059126280410a83eb07de3764548813f01be04dc0b940299522567c58185b5060a20142fe802905c219bc55387a505a2258446e955c871f0e3c10f86fa871f12e45768341027e567c58185b5060a0e3c1608a7d01c6215c0cd81a114562acc553438f900a23b42ad8aa70ad61bec1c783d88ad71bec1c995b68ab717f42f585f90be6156c51589430df5156e2d683b70ed50c064498a0107d60fbc6ec8a91068204fcacf8b0301be275410e8301111605dc56e80730a764d5a180c9d50ffe16d418288d310ae17146fc81a1059e19bc553402587be0c0401295550bfa17ac2fc85f314d20f7c1809555004a08f45254025921e0f7c014801f004a005c4bd89cb0b5258c406f8f7d12aa21ec11283e907da1f2453b93f10ad602ec2ad8ade8f931f24325497b860215441ef83e907de257e2d484fe921f0c0404483df2aaa2b74180890f07bd24fe2d68504921f0224acf80df15ae243c50e858326061bea487c3e907de16b4282871f0df623ae1138dea8113154404493568f93037c014801f004a005c1a3955b2c611716515830513aa066c3ff88568b4f130c2ac43018602169c500923d0df6037c2fe85eb0bf217ccaad89e88b4f171418083df0f92169a2e2c30107be23ac1f483ef13c213fc282871f0b8a28043e4c54913e9171650d89fd01be20cc4fd8953132617143e489e491d716a41ef430182820d3439f83df01be1bec41a821f1ac60f6418094268ed720fc3d686ab0fd90c061a6888d132605cc180876a87b3087c41a834d01be0fa41f783d911e223d44c989570ed61c7c282857f0b5a16845c58a2a8ab71aac24943df87be29cc1ef8b190ab6282c1a685fd0bd61ce406f83e907de1bec41a890f043e0e8c51a83d911ea255c282857f0b462e2c58848bda15a0bc485b455b87be17f42f587390ab515ae11288bc8ab70fa41f785030aa22b921efc55b0df620bc91e83df0bd617f439c80df11d6281ca4888f512ae)))) (q (q (ReplayFast.packedGroup 6 0x23244cf96790f96271456184b927fa2ad21c1c19b11ba262c11f882f0432217c74d430591ba262c11f823b04720c141c1890f034e20144458a8b142608642c2885f14cd222e4e8823b04720e0c0d383051316265c26189cd0b0e222a4cbc23b04720e0c0d3823f139e02ec4e8801d100a262c4178195070a1e7446e82371d36274c5068245132d274e9f18227098628a24e7c23f047223742f685fb139d274611f823b04720e0c0d388dd0bda008c2fd801501aa273e5be943a939b28942c08a289117161458048058472243c54188dd047e08dc402848b111600741228a3c900b237411f85fb047250ec1868805147923764c5823f047608e41d583b511ba572450c498b847e08ec11c8acd13160e441d48aad2b9228ca4c5c98b13ba08fc00e85fb0472294c4e68245152e243c55682750ed209947f2915902160c34a1d49cd94a6262c4ee823f0bf608dc11c910b052a0a5c822912d02160c34afc498b803a0aa44c549cb8b0a51ba265c82f2c7e39b44dc43ed950a2afc11089ee87b7007415482c2872b06a42cb9378847f132c1f6801d055229645388a3714ae29944178395044e22fc47888ed111a4b3c4e082c3047e3b941ed423f81ee4b3c00e823f13634ff41edc4b914bd08fe00b823b046e00741228a551e5629942d985ff0bda17ec2fa82ad29ce1cec1958325027a053419689e72c3e05dc11f89b0864708ec11b83db07ae22fc10f832d14920c8c4ff44cb803a0aa44e084cb05850aae00e83cd047608dc12282ab14aa3cac6e28a6113ce16dca3049c1803a26ae15482c487db29c411d82390706069c50783ed075a29621f6c01d13560fb44dbc245146d26ae4878a5487db08dc11d911104720e0c0d383850f3a0c1452c8a3714c6283c19b858505e20fb24cbc2972215250e00e8237047250ec896915b021609d480882631475243e11d823704720e141c188132abd222e885829722591fce13a8a6c8ed308dc11c826322150f7e2588a448677007411c839f04ea3f92160c2a906390076b22833b157e0f7cb2287f311160cec575801d046e005448782c10dea274c52480dd04461da405d80fd097a21ec04788f31faa0cb41ea47699286591419d82370fe6243c1608a490ed2007411c8015135641024a1d645067608dc3f9890f0582292437a86ef003a00544d58cee921f1da41ef96450fe6222c19d8aeb047608dc58586b3059a045c0888a49121e087c4ff894327720cb4191c33706462a3a4a1c33b2c8a292411b82392081243eb2287f311160cec57586b30ed20f7c11b82392082580a3b4d645067629921efc33b2c8a1fcc1c68769154a2afc1c88a6486770cec2ff85ed0bf617d41ef88d3897e56521efc23d067612fc520433b8676265c487433b91a61fcc445823b003a08dc00a89430676022c1ef8fd5065a48d44e28ab513de089403c928910f222340bb813f02822a0c7958ab887bf234c4a183de8677234c4a1833b07bf191c37a8c9d11a61fcc44589c5156a2ee4561433b91a60cec4a1823707be3f541969235136e155c55749b791a6250c11b83df1faa0cb491a89c5044a1fcc4458ab5136e27021efc8d312861fcc445801d046e0054039808f088e332491a89c5156a08941ef89b7106e2b0a4deccc91a71250e46989bd1285270656188372cbe255443d897f2731250e3f9838d0ed22a6c1cb8a588677234c3f9888b046e08e44e0833b132e272c4e28ab5159208944198f7d12aa21ec52c83df1286505a4e5c33b132e234c4dec2271076173c4ad88f706864bd24cbc7f3071a1da44de8a3c86772704469823b046e265c51e8a51246a4c14196833b13c60c8c51c49c18bda17d437a8666932f234c3f9888b046e265c7ea832d246a271455a8ac910663df44aa897f155e4dd425e8ac2932f234cb2287f31116007411b801500e6023c0458447199248d44e28ab5159208944db957f07bd234611b823911a23f044a1c299221d234e48787f30476007411b8239002a4d144e5883b1382234c04589cd0d7e0afc37a820b132e3f52469c7f3071a1da4293801d046e08e400a894311a61afc25e82bf2c8e082c6e949cd8fe6222c4eb8aef1406037444949cba68a1fcc487838d0ed22b0c4a188dd046e08e43f986bf057e07f410285af03b527061c68769137b28ec1c88a369377053cb44490f859a243c25e8aae936f08dc11c87f30d7e0afc10581fd0316007400a89aa935b1ccc3cb49a9906e1acc9b19416921f243c16649a58c8e1b6a4ccc3fd0925243e45f88f510fa089c3f9823704721afc37786f5057e035c4d4890f01fe26644d2490f803a00544de89bf1332243c4d5c4bd011d26a611b82390fe61afc15f80d7107602eca7284bd1391269625e8a40933301cc2ff85ed0bf608dc2fa823919de410425e9594932f0d649708362932359dc1dc497b81ba4e3a4afc6b32ba11ffe561883b162a2aa453585ed0bf61abc11c83bf145a50ec2c387fe92b3448c13291e4929b087c1a7802492870e343b4892f14b228641ce8a9a925f24bc507839314ad24be1c883a9142d243e11c83408f6f03743db48dd94b22b341cf8a9a91a729ac561839115511da611d823907060e1410288150ed1234611b88cf95963ed2463d04304c63ee2449c34f2cc1222e07986c90ed11fce3f98a75097e0b2242fc2a327c120ae25882c8900b) (q (ReplayFast.packedGroup 6 0x1da600b8f528e87005c99d4719802e262235bc01725b51a6e00b92c882ab005c0aa4601802e491a2fdc017249100ae00b802a8bdb005c30045a5847a2dea2b7c7190ade139a2c8c7c10d3d10464a28e030821132e15485e28973099486b43058b062e12161c01d05520c1416143dfa21e3f4a1edd04304ca41e21e5c2072c650f26133954687071eaca29433b8c36553a191c1ab0e850c2e0209276858b14f49fc42ad90764a6213ac7ab2ae9079611381e4847f02b4a3840ef802e0aa400e80ee8323064428341a1866a4f4a0ccc26f254904f61e58f5480530d349ff40238c1e1a6a00ac239003a0b1400a8275047e2704377943b0176044426084bd0962272456c951b15a100564e082c5047e0054014801d079a08ec11b85af0d56066401194070b6a068418289bf01b6089415680bb0646297c35b941728f621d409e92cf11be0cac4ca92ab06162952191c4b113810c26258846a860b13144e042c586120c14162430980521bbc182823904764cfc52b823f2876130455280bb1386007454d883b1e190c1611d823900524cfc52b823b047200a499f84c3154a0c145548837003a1ad400a80d1047e414436c898511ee22fc54d4305802a034411f823b047200a499f8304847f08fc1ed85ff0bda17ec2fa88d2855b005401482a78b5e077a11fc397003a08fc35a83db002a08ec11c8029267e03442619051154a12cc41b8a9f0db225e4967829327f908fe1ed8111047e293426283da847f0f6c2f685f5022e131453583c911a10666014883f002a1aac9608a628047130453240158332130c153801d05520b1c11f8023002a283c06a8382854f08ec11c8029267e08fc4978a18847f066426182a7047608e4014933f004600544df89c301aa08fa153c2ad01ee08ec11c8029267e008c00a832301aa0a9c182c33b14ad0a9e1ef8305055a0664153819b0b6a007410b80db047608e4014933f079a132c42b81f7097223b446588e714aa58fc1ea92ab0fea0c244ca44cb847608dc2c88a551e5629840a084ca8b2304fc265d55513cd0a9e07b8023002a035415343df86460c1407b81990046005406a802909960a9c1ef8a62854f085c00e80db0472030482882a6899700a411d8239267e2a8c1efc6ef07bd12e600e80db079a08ec11b885703ee23b4465963f07aa1fd441a832d055e572c3f98aaa87bf21042c84323a5460072182c0f7047608e4014933f1536008c00a80d5047e2962156c2ad07260e7452c42ad847608e4014933f125e2a6a155c74b2909079e399836283330ab40cc823b047200a499f892f14b106661568a65141e086c11d823900524cfc52b819903ce0f6c1558a59003a22fc47692cf1dca12cc52f42ab803a0c1411d82371e56298452c8a37117e098413288f5055629b42948c9e860b26dc52a42c5ad620072156c1e7047608e4014933f003a008c11b801504ea285c55282c5052a0a5c18280d5138650ec82280db055a1bbc554883725790c1611d823900524cfc18286ab12850c1611d823900524cfc50b823b047200a499f8a9b003a08ec11c8029267e4f4455442c5847608e4014933f003a09d450b83a91535079e0f3823b047200a499f801d0552296453282c3058a24bc41d832311da4b3c4d841e7847608e4014933f003a0c145528a9b125e079c45f88ed259e4ff42598a9e860b12e41ce8305003a0aa416284cb147a292445f88ed259e4ff41ef44cb847208dc885876904ca3f948ac810b0dd650ea25cc305145200744d5823b047200a499f801d143224bc45f88ed259e4ff44024305847200a400e8023002a0354828823f145226e41828a2d07061aac11c960c870700a411c833b8d5650ea182c6b5106e5044971423f805200741548239073a50ec35582c683cf005401180d5047608e4014933f003a0aa44978dcf287500a600e82a90586130c0f38029060a262c11f801d0972132c13a833b0705132e50b8587154912e650c8587157d0cee4c581e7060a237419d823e8707079c18288dd131608fc2f685fb04721abc8ad86990ffe2c2a19dc01d105e0c8c47692cf11be4ff42588a9f27d2287a0f3c5ed0bf62df411c88dd003a08fc0f382750052262c154943b22b602ec06887bf059212f45578f0d1391079e2f685fb16fa08fc00e83051536262c41788dd047250ec05d80d11e1a270a014c30511ba262c11f81e7153600a434c8aa909824f5c5524029860a079c54d802911ba262c2f685fb06762df4905433b8b4a166c5528aa3044e4f820f3c02911ba08fc00e823904ea455c0f3848722b5079e00e82a9058608e411f80d120a100a618288dd131608fc00e8023047200540f38a19142e09d4014905101aa042c19d8769141900a63d0882f293600a49f141e7860a23744c5823f003a079c54d827503321f2a0f3c98b047e007473688ed259e237c9f48383052e262c73688ef12ee079c46e898b0ed61c7c3e641e78b26079a1c1c30511ba00742f685fb04724ff454f838322b612c43574383860a262c11f80230472005434c9051155212e406a41e7847e262c46e83050706007450c8a25142e1e7c13a948903ce239446f8a2d119223b49fe84cb100b12e450f4383860a23744c5823f003a0e0c55d8aa3105e09d4acc82a32bbd0e0e18288dd131608fc00e819b07062a6c13a87cba7d2239c47288df112e) (ReplayFast.packedGroup 6 0x3a7c5588e0c88a3025c2de85c10ce2114c2358f7483d7070405281bb14423cea0e0c6f5295506ee1218825102e203c4cf81eb2c4902f671b82ef1d5d029605e80d908f60294064c7851d4902f605280bd1f3611ec2bf8201041216f406481bb026e04f460d41bb82ba13cc27c857f0b7616fc100820914665284399844b027b12140ec40c9814a11ec05e84f900aa09941078201027a03245df818b16d504f62de8c6c8193029423d8f9b017a04f4389840104762084323881d0c8a17b433882cf09e613e401e860b00aa0994025857f0b76080410485b10b8228cc0dd81c11aee3d1402d850f0a2211b451685610ac6120c2428a2b1bea28340ec81c5019207cc0ce8c1d135e0894368857c838315741f380a508f63e6c05e813d0e26100411d88210c8e207432285ed0ce213cc01e860b00aa099402581bb0a1613447a088a508ee11e44538a0d048106ee2df8c6a827b13cc27c803d00aa16ec2df85bd091e04f41778eb91d6a06ec5098eaf1a5a34bc9228583179a24420ddc20f040216f45df9533031654fc759413d89e613e409e8bbf08a2145209ec0550a2a52bc2ad896505de241c75a89fb1d5d02f67cd80a500aa11ec196857f0b7e16f42e080bd13ee13fc0b2953d0236006c2108d13007a182c13283f311f624141778515120e49344448eaf295e04ec02d927d24be259c92281bb0382038c09e40bd9f36182c052805504ca012c23d85bb0b7e13b43c3855902ba061c51b83f329ae23f46d8884d0a86194c0e286cd017a360a51bc5bb08f616fc05287870ab2061c0ae84ed1f3600f4305805504ca012c7908da3023e013c040886310ce22144b5813b0ca6071436680bd1bd128be7d68d3a88f702941fe8a2f01b211ec51b87590f0e02bc4fbc55b12d2240c73d857f09fe0bbc4fb4a3786c6154425e820f040252940c54a358f0a0d8a517c445103a083c2bf83fd09fe54f41958d95014927ee28592448a6b0a5ca14444b8b7616f42b585350b06160461140e18896061c51740a5903a083c51a857f0a0a54f419580e10a0e1e3c05289fb0aa20d8251ac483014927fe2de85bf13fa53dc4ff8e3e945f16ec2df878f0ab127ee37594aa814b03842df85c1146a02945178f5c814b28d44fd80e1146e28e40528e36947316fc2e08a2f1e2d28de1f88a3501c215fc1788a370a0910d62df85c1086a5b4a51bc5bf0b8254f45178eae946b27ec2bf83e313ca28d430a8e331c2614141f98631099e54f451b86ff1c3928de30a88fb114a0bc451586770cf228b423e8e82946b27ec72b49e59ca60ff41f1880f102e15fc3f385bd0c2227942758e571c2638fc3e086310dfa34f471f855d1c7611f423c8a351c2d279640788170afe1f9c72b87c113ca390a51aca0d0cf24a52519c46d141527961fe85bb0b7e08242de89e51ab6357c2c18a1b185e28cc5de49e587fa16ec10485bd13ca34f42958583175a308c519c485299528c62948d34945f18dc218841e93f727ec30886151f6127ee40788170afe1f9c07083031cfe3ec4511803d0afe16ec2df85010a0a52fc7c3878f0ab2047c0ae81871b92098c17e89fb1e2228bc12088ad110e04ec0e284851c1928be14b876f1d3d28b62df85bd1d6653dc7b04a298eb23a92070c47b01c212145144a2b8b7e16f476394f71f0928a62bf8a278a0a288ea9e89fc81c303845114a2589061f9a070c0d90afe080410482651442383407081c503b20ff45ea4a238afe16fc2de8a211c1a0384a9589fa94430c0c0574a1f9e6e0d6a50ecd931cca3ab250dc52b1a6924b6375892c943305a40b58d98942f0364b1283c98792399250ac95703ee14442e74a139d6a142c7574a0d941a284c23e8e9c94270a8c6604a0d9c0e37d414b855d1bad282e7b2855d1ef1281e0278082940b00640474a0382825352500c221069a4b624ffc3031f0d27f64fd93231cad27ee18182ef1d9d27e60278051010527dea9e8eac93eb16a4399933293df0b8c19549ed8dda5ae24f5c3032079022e00880190166022c0c0961c93d3348c2958ba093cf074c04a49e587fa350a2fac5f502a6147a4f1c0c1290127869bc83c0918b231419549df860642e24eec7490f29276e4268e2113a70c1c4e949cb8336272a4ecc22909b64de24ebc8370db525062c2894093ab137428f49d38caa3bf404049d1a59a59e20ffc20703fe366a4e7c601031527362cd81a91371272630c86ae938b01b46c8465d8cc219742f649c3818253924e0c22b01a216ac4dfc8cb03b126e61159300936f08a499681d693634cbc62f49ab92b623dcb2b499f84864c7c31c9624933b0ea49eb49978b521fba4c5c5bd0b3249ac999882693131604636459589ba51dc2ca958c930b2614a68494183364d7c4a094ee930b521439992d70fe62ce23a6c06507dd17d628e8e5b0e9a0b82038c5f50c7218dc038802a92870de41de492f9b725a0ca26490f903620343c946598b1e14e42e981fb28ed195e32c85d50cad239e0188e0891cb18ecb274017802e4e4a470c0171f15237600b96d68d07005c3414469802e11a23d7c0170f5d234e00b96c091a3005cb6548cb802e503a464c0172cb9222e00b88e090bf005cb334857802e5a12420c0171e95201600b95788fff005c5d847f5802e26723f9c0171b4d1f3600b94dc81cb005c07247cb802e4c223b5c0171e49))) (q (ReplayFast.packedGroup 6 0x16ec2de82f504e2390c71f8e370a1631f46408c7b0ace16ac5ec4271801a02843f2844a81230244b12800d014213c4196820f0b7e08042e0818d027a4d349b382f71c8638fc71b8d890a1605bc5b6413d85ee384a048c32d001a0284107881d04860ca402a84f101220bdc17380af1c8638fc70e871305c213ec00d8e33084e185c0208e372a9627ea048c00d014213dc02ac2f705f2395a006c411012202bc02a857f04e2123c09e8091015e036402a82711daa3b0c47e884d04ee012c304800d0ca623fc425820f103a589412183292852112c1778ea30e260b7c976836f1de23a1434c850e801b024405780d900aa09c476a8ec311fa213413b800d02ba16ec2df8ccd05d504f604880af00aa00340ae813c85d700340ae8091015e036402a8d9904d2589409ec13d1dea54f42b4427781220154407881d0eb21e4c2a7962500aa09c476a809101b2012c6de82651b3253e41754271801a05740488055101e16ec2df881d07fa0fe4006815d01220154108820f101e16ec2df8201041220743cc8270801b024402a8211041e203c2dd85bf0402082440e8435082200341fe84f90f320634138d4a11dc1003602a84110122036421a962504ca11441778ea30c1616f42df94f71dbe047c225881d041e090c194871305be0dbc74283e7007a09c46cc857f1daa13fc1f98cc711f6241476b924d115e016c92f824104ee0032228c091015d10d60488055015e10441818ef48823024417b80ae87f313e4a3e42eb99da3b5a138c091015e024402a880f103a0bac1fc82710822555c3c9427185d60fe4a9e805508ee0ff417583f92a7a01cc04880d904e2219c48282e9143909c6138803101021464503441185d60fe4a9e8201041e01cc02a8189042216ec2df82090ab2528475c82e91dc10fe6100820f00e601540c48091101e16ec2df881d027a3b7c50b8f2107fa13e43cc94a11ef10bae100820f00e601540c4809101b2012c407881d099e04f4b12826905d615741fc843508221d643cc892109f235d221ac09101b20804107807300aa0624267813d2c4a09a41fe82f729ae3b52208c201041e01cc02a81890afe16ec2df8559197d0fe60488055101e16ec2df881d1db6285c78e83fd09f21e64a508a0a85d701541078201031216f45b7413d812201542bf880f0b7616fc40e87930a0252fc2ac409185d6120c0488055027a0fe42a18dc287f310d402a83f905d613e4048813d0a2211442d884110afa11b471d4411886a1bf41fc85bb05d60ff42df8201041e015404881890ab21d646d6847d08f2363c2088d828afb01540b3846d1db5144677a85111cad114609e809107f20bac27c805508a2150c3e08ef502ce395a2a1ce5302ce3bc209ec3f905d613e440788170afe1f9c100820f00aa02440c485bb041216f409e8b5e886b080410783f905d60154048818909d613e41fe857f102e203c71f8edf1b62059c21a857d0fce2eb221ac3f905d613ac71f80551dbe02446d8816709f23e1c100820f031215fc2dd82090b7a1eec3e08b5f2a163e12048c3f905d613e421a805501223b5c7ae82fb1c6d02462a183f905d60ff42018401012213e42be89e48123018c99e85530121150e1fc82eb09f2015418185428b630fe417584f9101e205c2bf86930fce0ff42de855d1a7915f624182ea8a870bdc77a44d1a4ba24945f842eb80aa15fc26885052a7a150c7128e5705d638722a1d53d00aa150c77a856985e63a8a2a1d53d05f60ba4767451182ce3722268c4d11c6601546ba44d18a22134228ac4450cd914461fc87830c36015410785bb0b7e207430b83f311fe212c28a82f705de3a8c6b887130f761f8c778850f0a223a1228ac3f90f06186c02a820f0b7616fc40e8e2505ce38746b887130f761f8c729850f1c2e14461b782df088a0ca42ac8e592651143e14b80aa89a30154225c44b1c4a0bd4716444b85ee0bf476844278b7e170421343f987f254f4268844b05ee3872225c2e709a10fe622583fd07f1109e31b842689a3112c02a83fd1c4a15fc247c4ff2a7a11de1778ea288a7045c973444b903a01542df85bb04120844107820108ee3b840c694a129a238942bf85bd0896076417784531d4511ee5d28ba70b022eb223bc08300aa083c100818d08ee05ac0b7936d1b1111de041857f041208042dd881d00aa16fc107818d294253442de8b5f03b20bdc1738e1d08a753dc9d641bb8666336a052c0a506920d0c5c940a596d60d1462d408385ee390a02ac1bb010602942bf805501b211dc05280830afe100499e878508f5015610782010106114c0c580a5048615fc40785bb0b7e207432380550f221404a50953d1f2e0bc475c445381060294121857f0402114cb12847b94461402229c45308ef141c30d87852679114e9b3840308023924a10933c88a337243e08dc2888318e433441eb9a86286c5d641c1913e11aa041c083037712fc2d0411d8dd64b7a041c0a50afe06ec0418441144d020e05281bb010612142bf8817101e080410481d9144a112a041c0a5037615fc0f580831b92047417985052a7a364a08ec1c1015d020e0e080a5037602bc2bf85052a7a020c1818ece810703640528243010618241f988fb120e3a3c01a805107c6012c2df85bd023a21241798451114a1be4273801b08a63dd42b4809b08e63832229c0a7013a) (q (ReplayFast.packedGroup 6 0x29de108825c94eb0384108874f04b929ce18d80e08beb07842fa41bb83762e62538c7b10bd9139627287510bd929be2288504921f005c4874a6d8f6a17b251eca3d1f9e05ac81047618ec61d82535c5a9092529a62be84228e9f1d4c3a785ec94cf0aa400e83d305060dd430080d894cb0aa400e86c70d8623742aa468b8d160382531c2ef230129863ba878101c1056e010815a94bf03841c582770ead29761ba83b894b30dd4059845894af0dd406c404b8096341a52ac7d50fbe0382529c77b0f1a0382527c4b12d052936a2685589497304c1ce8cf0949315340c64a4790be1e4a522c0c11815290e322869a9483190479a420184021aba51ec16f02ce43e251dcff52b1e46a251cc83d0fd128de1d88c74946708140fe81da944b204c404879283ab07545128c0a83ab0eac1d48c2283a307540e880d8945b307c1d48d08945748e41d483ab17c124ae114892a944f46c418190c88403217c1004a25876a3432511c60924d128860c0817b015105f60be818301b1040e087810301b128763058611213d286e11581a703b1286641e869b0fcd285e34b84cc942718049404a0d89e6147a505c7af0ae9281e8e881c520e527fe3088615220d27f692e89252d1e002c26b49fb807252cc4fd428b8d0a0a2a4fdc039024527e6b54853093ef24ec29849ed903e20443ca49eb854619dc0f949e58cee49ea4e2c9eb214526ce13b82e08ae715cc4cf49af935e423c14a9162935f0a5c151905493571b94ac9499f8d1611aa1c0c381051d266e4fa82008887110c2408453022e1bd44cd84cc8af71ebc2bd499b89821a5c33649858f5e03321f4c3cf07d2038249ed2430dba53da49ac2a111d30a7c84b446591a2119405c4105820a0362473c37901b12396860830305de466a46cc3b905020f0a454c11707dd227e2328576904f0bbc17b917c904b11b44204821997632cc2948cb6903b161c2c08c1a902f06ac01540f18c3a110cb64804508da12cc25580f1011d203e1c88c9c8f3707f49e4471d87a2053406c471993564caa2a0c3570a811c5e11582708e2b08bc07480d88e1b1374acd46fd89ba164ca6946fb86de490a35bc231029e56fa340c53f2865194e07782be8c570acc77445c7885e1bea2e0c06b00ce03622dfc12f0e3a38522dec6f5011116ee05980d882e308641a281708b63186438c88e88b4b0374112887b12fe510c4eb400d801a27122bec00d11c9022e006808a8ad300344c24567801a27b22a1c00d0b8d14d6006967c81db00340764519801a1a02288c00d29bd13660069264830b00340c2448f801a2362172c00d05c911f600696d481f7003407d4479801a35a223bc00d2c9902a600680a888a3003438a444b801a1c3221ac00d2ca1109e006937688230034afb43f9801a5a1a1fac00d1af10f160068e4c85d700349784281801a1e6a13bc00d0e2d09c6006948e825300340944061801a0182109c00d13350846006931e841f00344d94209801a4b5a100c00d0d6d058e006926a827b003495940e1801a209a06cc00d042503360068715019902f600689c5084502be03193aa814317c42f48668812b18c4452409191522134aa9405583364d0a025cd030a562e4a006c04b001a02842d4805481070a8ca1440558b560f0a025c055126a012c10480552c4a03641328163001a028478780831df650a415182971bc63a1c021810b0b560252041c00d09f60282025c0550412003405080af05fa02f40208209001a02843f0861f00aa589406c82650c16012c0488ea71ae21d64a05405584220154104800d0142038427d85c102c64be4041803d05fa3c0477f8efb13f6185caa5405580aa058c070893d027a18aa070c209001a028427d85c102c64be402a80e1010602447218e371c7e387471980410c2e4a4447d890713f604f4709416382c6367417e8d8882c7082400680a10402058c27b89351e05058e10080d90412589413489f9001a028427d80af11ce219c4828e6502c5080610480550f0a083c2dd85bf04020844293827103161692138c2110a4e01541048785041e16ec2df8201031631fa108c209001a028427b8f0305fa390a104c2091e220bf472b420985fe0c0c716413d80c63f1a099c033009e098c0404083801a028426784f113fd015602a80831dea0c0c712408380aa0244751800d0142083c40e871301060364b12824306520b7c22587e506de099474281330c46187c76a85351de104ce00680a1101e20746b884f70f31020e02a80911d460034050861b010616a46b8408380aa16f42df80911d4653dc76f8e2504120844107820101063b840c6811f001a02844128817101e17043ac84fb1daa00fc225813325f23b5c28583f511f64964483892513f6136472f85e10bba267c20993af000e0aa409e843708920f1209ec36506de0a0474241338c2e366450c95b3120224ec983952f1be102f627d8efa81230bbc1678055001a028410782011c4a02bc4fe84f709e2390c71f84fb1c6604cc0208617059e170497c8091017904ce0c58a348123372c0994083801a13dc050405580aa003405084f701060034050805509e2149c138809104c20bdc2df85c1027a4d3471f850b1c6d09c6048834306920cb410785bf040206345ca409180aa003405084f705ee16fc2e0832d103a083c0488329269a003405084f10e3e) (ReplayFast.packedGroup 6 0x34341d98c0a9b97045c2d08092917b22f41778303227d37268cb82ef21ed1ee63c0844b0f71370e14f909e9b7b57749074d5b8bee356a6dccd0b0c9e34221d3c3a7074a308a49acd0d1a0e160468248e991d20a8c49a4db1a1f20bbc8cc47c981de1f225bec6ab0599290e59c8a4286470e2c1918b7c91474144451437786ee0eea6d6c26524111ee63dc8a609b4f0c541b880d89b471f643e78a829b3b15bc0704d9b8476232a6ccc1d3039e036252bc81b14ad34462f29352980f049c6884a4b980e292cb004811903e20443cc4b6796ce0cbc5b44d938352364a6cacd8311b9364e2cb8a869b23435c177917e98970d246254d8f8c3e14643e786ae9b1709442a44b89ab6a1c4c3f4c12b024e1fa416f4b7786920d0c5bb4b6586920d0c1988b888d171a1c3454b15a77a2d9256acb1515aa0d141a68c649b130fe453b4d8587fa2ef26c1c68d0d1229826bcc3f906b12f9e3c08be69ad701046b547eb907a1faa6bbc1fd09552a0e1e88a829aeb17bc2f386689ad700e401e9032984b30945bb4d69902620243c84d5f9abe54a26b1d30f1abf5b3c23a44e389c6282a6adc5e90d5d31ee27384fc86ab0d54b094c0998120bf417690c29813462417790e897cf1dd428c88dc87d3210c1f44a038a56280a4e1c3a9138527be0a689ee957b0e8c5f34a9d957a3022106c20d1539143e308850e913f00eca96474d8e3631ea386c7b30e1903c60788442836306c444f471587a61c52354c42d0e990b1621c96cc82a7054c16246a58d521a9416185ec8423090c1084d3d8c82038216ac03505a934761d496489a27086ca1841f3854607ca33fc2292c95104633f8410916309a44584b9985fa0bfc86d4b8d80224ae255ac2c31569022e058808a940b00445024ae195c22e641a48c6095c30d141a18b7088a3114429049f395c256e44f941bb83760d141978b8c9a2304ac06c4cfb96e631bc9778c5a98a32f5463a83ad18b52f86421879297a32f4462883ad072631625e8cbe117a22f4a02ec05d184133c641793de99db362c87282ef2309336e39b8742999b17ec2904cc9a46248846bd901c956b1d0c55a4cc7aa822e4a02ecc01184601745fe4cc189fe04a40b2456f8ade141a657c755287d32b61d38c48970755ac5c1834519590456b418637289a107a082c1150209314e6518c531729139627280e098133024ac08cae997f3da411785c10e2a4b12653c83f0fd9305660a8ca8993f32dcb378ca299030d2c1a18cac98f70dcc16f471787861c5c1dd4c5f8a4e396c5de4c53874a2faa617c11703152b063d68ac098530d3cb374c25acde2dfa60dc8150fd93056ab48cd2981f3f64137960698130e9c1d28bf897b309ac1308fd6979b2f34136826b201d2f368d6826f1fe92dbe5b7826d04c244aa5dfcfcb04c6429a5decb79196e14ac659499193220f0a5dcd1d904de3fea5d8d3e719752eae6518c9d196d2e76ad28b9c842304841084b9da76a1d0a5cacca3246a32da5c5c1cf02052e1650d83ba96fb02d40154a918d762a421aac35517260d445d5456b8ad6207461185831a792deeb31853d09e6493a5b9cc7518de161c5ea4b6fa22a09948d64acba01a09bc9044a47852a3f9214ccfc1221e0a6456545678d521a9437686eb10be291c3e7856696db57fc14f829320b12cf606684fc96433ff413791de96331824607865095172a2c1df4b178082288a58ac34906860d2c5ce4b13a22e09948dd4b1184c244ea587d143052a41b2586c6bf1fd11fa61e780d8802f005400b87e896171cccb2d4b0985420a5c8ac4aff95fe3faa583d141052e46ba581c0410c5e2c0a582c29705464172581c26514450e7e14b82a11fc907560ea81a7073d2c060aa860106c1228ea1d829f114524d649a908495ff0a4c8084afd8c2e2bee131944495f357948b7435586aa0d3c6854af7a29e0a4c8d74af595a609ac1a04af38d1a0382474c8e924092bc67dc82a320012bbe14f907a95db0a84151906a95d70a8c8de4ae998b632746374ae798b659bc6374ae598b631bc4078c5295c7316c1978c4c886b210c3c8881f08692b7e6378b6b0a5631aa56ecc8b193a319a21ac8430f225acc21a4a4d86c6293221ac81308692b5e79596831cb529e6a508a792d063caa56acb69068e2dca569d60905460a5c8274acdac52476a564c53f28b52afe55f8c088adf15bc2814ac3849e00aa55fc3a9076a0e74679439f957e34341cf8ce8958320fc3f44abf87560e4467d4abd87460ebc1d88c1495772e64ae98d1c957302cc9a84ab786de0b7c2fb8b3a8eaf14fc3ab8a6f889629ba55ac6910bd91ed61e286688f6302cc147465d8f6a1ec432e4aa18c322a82559c3c5258511de30c966b2c5e1f7c3ea8476955f0a141df4985930a0382556c81b101a1e52555c7ab077d2aa69bf9286954f18dcb404a9f879e0384538c13d14e1295e4098a9e891f295c2474aa590be1e42551c7e30c3e2a8628c86ae953f1a443a74a9d824e26ca54dc62f0c5a446254cc61f1dee1aba54bc6ad0d4e1d3a54ac44b28e92a4e996838a95231ae446e951c82b700640ad4a8f9a1a1c946854a8da0a649c2545c9cd0f712a262e08256950f08ac0ec4a8590260dcc1954a838e9e038253fc10d0212010c25e842694c7298c86c4a7d907a0fe253dc6bf055200741e9884310be038253cc5272b59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc040a884370416210c2f186e7057e0df41fc490f957e32822b3cb650acd1ae635c82808acf1bd47ea8567071a344c25e95ec8acf044c1618d57121e18a42b3490f8dea044c5988d568d730b0c35c86bb121d2cc63998b309aaf1b3437a8fd51aae32b66338cad1875076e0ed848903ad29165228b369663210c4fa879295ff1d1c598439f873e2bfa537c53d14de515a011c02307f52bcea7f8af3167537a601d941a9bc700ec33c941a822712f46f181130ab251345c84de3897a1bd47ea8d1315cd377e2d58db498cf0ec41d18c669b9f1eb41dc4d8d8c8a2a7a6abd1ad1fea469c88a803522bd215661d8c9d1885171694885c51445008e42a8022960f56ac8de4af795ee0a845834d138a4e317a553d1bb04de3fda397c72f0e6e17b2469cc6f18b62f5463685831341114655385ed11a6114267cd00306063f22408ce5b10210d2e1a58c5b068e31ca5b2cb650b950e1616183cf153e204c55a8277070933c659780c117a932d6638869918e9317e62f8cb52c853386ad79078996b130462f4aa9ad062aa2647cc0705c131ee8589031053a43aa62fc18f0225313653383b898970afc2f14bd7abe22ee6b028ae896cf053c72d968104b92d760888de49663204c3a28ab495f333e4685880f1a810d2e1a1834b1a152bbe621966f18752bb62fb846f08c631ea55dc74f06512aa6a26841f1ba218fc1944a5b93e22f5a51bc6c9146d22ce92f9531116506865dc826d034128ee57c82a1052e455251bc0f3057d27de5a180c1183927ce15985e28f930a143e448e38566238a192c74f064927b62598119017926ae01a803f1f91236e5768aef1bc5230616688c10bc5231e13590269183041c15f48b192021d7c4fb488f8b52141a408d45f0a451fae13790008ee31874220960a8dcb1a646a146d5a96a4b2c5a84139895a330a089c139097a044a2e5cc4b16cd13c60568389856e568a11fd0a504c63f2209cd383022704e40898c3c841b1bd49c641138272044c5bc834902e732dc2bf89a1194504e609c8ad5027208f40b98388834309ac80f4173827205cc08995eb0afe31cc5b58c6f1066088410685cb18d6254c0d0823e82e704e456a8d8d0272044c4f694a113e613c40b98fd50cda59fc5ae93590c361bcc37287d109c918d69c682cc8273029409c423fa93e313209cc23f022615fc11e8c6f0272316a11fc1130afe08f456f8b6b18de1d2411094d118ea28dc31a87970f2a191c4218c5b047e31c231ac23d15be1d245b594d1146e044c51d85ab281908fe34c86d50ff633c20a9c52b167d04562d483c28227054c0898bb1170627b461e411382a60d5408a81531bd6475c4f68112841b31cc38f88eb18b5044e63981130e3e08346358c6f18e608fc626944d1aae50cc55492872d7e31b46b884370b0623045ea423f96d600a4637420d96d628046374173a4e2490428e851f0c82517a0a9c1150e3e02940a98c3d196e05cc97f8bb9177a1ccc65e8ca32c6e547c5e68abb196905ce08a8153187a363465b8a5b014a186c0b984c50cb63d3c7fe872d0e661d0c65e81630b021ebc65a4173822a1dc430d8153187a32dc05286690c7218dcaf98bbd29321ccc65a8cbd0b023ff4131911e82a7029408a8153041a1b342628843047e3fec5dc91d916d6182c5988173099622c211fd38d0e9208f456f420d82a602941068bb915cd05ce88e881125fe4ec43cc83f90e9231346358ce12976362446d801b111e56d44138172841b054c97f80a5022a1c7c11e8adf18de31c43a4940118ea316c34c951f1a2631b46ef8bd482a7029408a86f50efa186c334863902a6363431a83c5041a0a8c14b82a104c6231c884823f2229083634987eb0a6e0a8c11f8fb882a7186c33486392b2626ac3be815315be31c4553944d041a1ccc63a869914c52ab6241900093571dc43be861b0c5226ac0b18aad23b61bac6c74aad85460a5c1509075229608fc8d446af8e964e3231acd8d0c361df43b895930cd2038431c8d8f2c15054e30f8d750e661aba08ac11502a60e2431a89ed82262ee499e95f28c6b04540a98389047a2ec21c4d5eb23ba57ac946415395aa045608a8aad0f2e27b41c480a502a647747fd91d70f2e2ab4a2a81152cb6476c3e08635098a210c7a783f9052e0a8c8a59075156e568231ac1130cd218e4af98c8f191659a463341538f2e27b4556811507120294a2a965b0c6a054c7a790031ffa40043e08cbc82a708f456f874902a61e5255dcddf078518d6a2a965b014a045431a8bbd0786377c65b8cb5197a1604b084635814a08f431a4a7b8c6e19a231acc3d098a5154b2d8adf18de31d4638869923c216045b98ddf18d90e263758d750c321abc334863514a9045608a8a7b1b9e0e246f84a7b871229ec5d8920694f737ac9034389822a0e223f5cff5054240021c4c79728aa27b4556923f059a178c421865f14f60fe413b853505c20a14095838882a7210c1664115898a04543368ad51bd22aec5d84115822202943f584c50f2e028491f8de9177a054c1708c5f096604523f5c0a5098a1e5c6ba94550fd62724b1a8de29be337a46f5c23d2bd537a693f91a895772aecaf54b77980e0b8a58acb771629379637a82cc9bc741ac15191ae95772f341d18cc71575375e90f8d7b2459373e7a78ff505fe400a40bc385070e0a0c40b43a7874e) (ReplayFast.packedGroup 6 0x11c24980ed0ae60c8c0e08713180e2ddc3b481b30f9251020e0c0470382205c98788a318a50c8e2b983b906ea0dc40e083228313204c4048d8e810f041c26285510aa619b40bf854d0a4e0cb404385a90e2e2a74af695f9035e2f1c6bf4087845e18a40c284b30a7e02142828129010e124c05a893d0bc6062470041c1849e531c53b418987720f0c3ea87df14b22a5c1e582bb2b1502d62a9835a810f02d42b881c0810b021c068822f010a021c08b8189031e13d46da4257a3be435c0e2907883571a5cb114087822e04440428cfb010a317c2618085045e149c2a993412c76021c11d87f5098a19b44718fd51771021e042840304ae48fc117879b265a178c6268990810b299c04381ab010a2b0a565c62901b12b0e16189c094cf044453349c5852a0a5c4e24a678356095c11783fd0b56100c25994cb0cfe286c6da94630a7e154c5338d9b05c62f1c2f88a77883e039a533d5870b5619fc2a985271c0e591419684c514ce06bc6bf4a67871a0cb4af64a2f858600aa1facff105e240aa1e8c2090cd906be617966f1b7106ae51785e307ea287c1e8817f045e041c06c82c3098a15442a9866d09d6061c2a684f504ae1004201848308da06ac3f78a9d2bf22b2c12a856a83570f0c1dc8b3914ce06ac0d78ac3118128be1fa85510a9a20962938bb88f27193c69f43f582220ff4117811727660fd497b871d29e6095c26288250f2608bc08b818b27660fd400a92f70e3a095c24087f50a02238c0f08e088f2708bc08b93b307ea4bdc38e94f304ae13143c9843d104b02846478e008f270ff408b83f504ae08bc9d992f70e3a0d6c0c5814929e60cb43c9883d108a30d23fac40310491ed658295e687eb095c08b87b5045e4ecc97b871d29e613141ad83c3077220f43d683f5087a1fd23dac22f022e062c0a593b325ee1c74a798257098a0d6c1e183b9107a1eb453b87f50c3a1ed23fac5e3055200742aa8b2b1182299c142840510bd1d3e1e183b90b521eb4b2d469784c244d212bc4f904ae045c0c7425789f213ec12b8eaf04ae13ec1178085010e034416189be8bff52b46694257822e13e411785ff0e5a0d5c6f884fb0d2e13cc3c08785145e0ff4201822f0586273c0d883c30ad6362c12b8cac8bff28bc311873909be0ff427c84fb098613143118d110cca1ce42ff8ef71ae21c7c117835b0e9e0f440a68cbf031608143fa8dc92be215ac87e8ead1a62193c6a48d3b27de30826e4c56b1b913abe068867e9d5b57c4617cd3f0c9e3502517c733045e13e41ad814d185d0e3e51785291832160c6964257a76608bc97b871d03160524ada814b29e60b0c7ed89cf1ed20fd412b92e905060e3a753c29720c1320632985e298b30e441d58c58988331046218581189126ce14b91528ea700ec7d944e18042138466645f59cb617d2098c2c3005604c406a42dd85ba26ca23ec75308f92a6654c86a719012c6e58d8b589a9b16cc2db85b91a9934f605c96548c7b096431e92e91a793a8e07086450f5d3a7e901862f224d3a767e5826f21d136b66d691289d3709ac13690229b17439c17791868263232c0984ca18d8e362a1d1c3a3194110663a884189c0f1bd47034e99905e59ca2b9c0b50ae51d5e40587568b4b1acc2d24a5f879e297a50ac5b31429262e41e898a8d07187c3414017907a005a3b0c32d0ec13a1e64285831911334e6698ccb0b0a2fca5eec6dd0f56512422c4a5b97b6296c5ee40b98406082c05c4e8586725622679ce830392071c8174bff875e2af41cb8bfe87630e2407043a387460e5c1d88cf29d0743248d581c520d539feaa48caa9cef1a1498d93e497331a149f2956f191e4c6a095c2e105be04ac98942bd857a0b22513ce5f1732289a40fc80b103d39b611295769cbf0bdc17a82f921d9235e46b944e8a3b54e428e44198832147272bcc1d183214ac5ad48d180c60fba2bbd50103b10956505857704aa23423a7c74f06b5394e0099518825b04b40154e4f862e0dcc07042dd879e0b724a1c3bd079e03644a180e0918753ac46192e295671f3c3ec8ab2912331d44488c6e9c9b07140e490e89c93086c2e74e43992232242c38bde9c7f093c1ad4da39b460d8212fc31304bd38ee13794288e9f1d3c4624e3784060dc41954e2d862a0c5c1bf83cb01b138967128e2c9c67101c5a84e2d85fe40a4131913a9c4b0bfc13782651fc138760f084fe8673203419c4e178c5e5a2a420c84103152316462835a9c133824afc4a7b8c3229ea05cc0b90bf53856317819c86ff03641bf8b769c2705541954e0f83864262706c6170c2a182c90c4e0985da0bfc7f9826f2345381e22294aa9aaf355caea4e03844227c26fac1a90aed37c617081490315355e9c086d699031f346d1481f9026206c40f84e48fd31fa417047938aaa26cc70043d99902355a1c0c0b30701044e089879307b133ee2a88c5e986b314467d4c15986a305268fc54d18bd30d661a8d1f076a304261ac3ab075230d24f1c22513c527de52293d713ed33c66788c3c87b3044c0c78527097a13041ec8bb89bd7178c37382be9133316c63a8c6f165e226461e44a5894a02f26abcc3b068e311a598c03f006a3f2a3c9c22905861e4a2ddd38b0d3d02c605885ba957f034c06786008f271dac0c441138982044a2b3c53d0841044e08985670e96210cae586f50f26)) (q (ReplayFast.packedGroup 6 0x21149b5407780ee2d5c04285a117d505260398c5e8287050c2e18a9d0751050e5f48149179e59bc1a8814317ed05265e78be517d20cdcb3741438e9601dc5ab835726d101de5f5814317e601dc5fc882d0442283c5e78be9079a0d3c47a8957265659bc4d08bf70a4e14ac2bf94ad17de137438683fd08320522090c95503e24e1a03bc14317e601dc5e78c2917d101de5e7814317e601dc507852f0a562fdc5f78beb107a198c3a483f901c22f941e98121048a2f8a1e6c34f07b9050e25d8bea80ef2fac507814317ea01dc5488bf680ef01dc26f808502862fd42638bf3079a2fb20a1c14309762fca0a1c6cd028601dc26f8bed010a0f3659280dd044a19541e680fc82872fdc26f8bed0976050a03bcb57097601da0a1c07716ae021459280dd17e62fd441b86b1141e127c2bf81430a3a191c31986610db626a44c180bb1246127422784e30fe6266228ec557010a2994163449f80ee2d5c5e7855717e620dc0428b25044a1ac496e8bbb257e191c5328be2828701dc5ab80850a3a2fca03bcbf3093e15145fa854f164a01dc0a1454f897e2faa03bc6c10d8a2fdc4068a0f00ee2fbc4708beb0cc220120a1cbf517ee1ac45078beb097e153c592807717de0ff40a186c70d86299446e864728262eec28ed5fd14cd050e5fa8bf717d6153c25f8b2500ee2fbc41188151036283c5f1959102864d6c2bf8569295a1c3426e851c828720dc11086b11422253c4aa895b15324b3c43d897f0db6050ca754545893e2fdc5078a9117d5127e5f9852f093e2fd435e8a7717d9127e2978beb097e2c94b2f8955093e21ec1e6941689bf1af436492a1097e2c9203bc52b00ed127e26f821d17da1b245f186bd17ea20c424f932a89bf2fb42a284df17e51a1e2948f7c8a8b12d45f544df96ae2fb43648be30d7a2fd4418881b044a2fac2a28bef0a523df424fd2bf179d0f3611280bb01ba127c29783cd16ad127e1128655251203743588f7d129e247c24f840709be29cc5ab44df80e63df44aa897f1066154435883fd097a11344d28bf4879b20cc40a880d0d62206c507852917de4beca2e84df09ba101c24f8ded123e52b44bc83fd1d220f3434395e28cab0374358881b10ea21ec48f8955093e3df499584070a522d5ca2e8bee879b1ac453586930d561b645fa4077844220dc3588a112cbe4df44a7895512b64b3c48f887b12fe1b6c3028a9902862f8c3648bed1e92519c5a8941700ee027470c93d90195050e30282210b660f3406d899525c6492c07f804f0c5e19e4017809b0caa259492688492d2251cc0a1889a9533255443d8079257e4a245f186c917d929de2628b2510663d24539c079179d299e40a880d0afe3564a564a59897e57aa525ca4b106e558a525cc8710623222523c4110401290e575906c876351c41d8427f8cf209fa4e4c4111391065e01d8196947f40b414b903c93eb203460d427584ea1b741e046f18126317a335c637086239ca32cc61b0f0a19aa2e9c78b0de219b22c7c58f09ba19642e988132ac114d607083170a69273e01c8240932f00cc94740ef84721804147828d01de14424b7cb4501823082473c6f50a2921060c38dca811f004c00d808e902f106c29147f5947e0a7c523479b8f36333a3e4d5cf18411ee6987849281cf0c6447380e68f3748d4655476980fe4c6470c4715924a135a117ca4b045e27c460246978d6a580a31dc63b258d0ea65f98c9d17d10e4618a80b301b108be11783a918060e4460643a9873a0ea4675457b84ea58bc2bd439987320e9464b45718a0e141428d893c82ff2af45ff817e8adf2ddc195454d8fce4ccc52144fd89fa29aa292c62f049913f61c1899f0fcd119671f85e287ef2b8c57343cb8c4a2a921c9c611272e367a1bdce8717bd0dd64b78e6a866309bc7e743239d362c82117cca517da0e4c64d41ff86860cc464940e7857629ca059c0b306f63c4c5bb4087903e1492042c1170222021c04285ab0cfd0216043822f064605342a88085008e2b242f182a901d21c5400e81a51196093c0ff80e68647021c50f932d299507fe6c985ab0966561c0ff8323083e52c438b8a6b0c7e29521b8c733132d021e088808686474c8420f4087822e021a0d9ce7702c1021e0d9808718bd06ce08b81b3010e08bcb1d41b38aa615342a8853f0a4e06cc04384c50cda313c1918bb9035e0bf486b4323989e19b45eb81af235906ce08b80871a3e021c191822f2c76317c2a885530a7e02140ae84c50cda317c29381b307861f8c7064323810e317c2a985510a7e0214117963b098a19b462f852702ba485c0d9428784c244ba0e0c9f529a106ce26280f7189e2ee45538fd5035e4e747ff83f72385021e08b8086831748248068269225105fe64b839917d1052e4fa94848293237427e40b7a73a0afc51b94b0816b06bc5734087845e021c0c5814d276653cca2d8085008e131405a8015139e052c05b8149090e141c660861f17ba05820a4c085045e021c023818b0292053405a8015139e052c05b84930b2615fc53584c3097e53cca2d832d098a0d6c2f185eb050e0adc14187b9121e15bcb0783d12bf1052e4e7818b029605249d9945b108211942378164816b0f0c447940d06b5021e16184c50aa2154c04384f7096605fc2a6853f0a4e0cb4042822f0c5202d42f187150366187c54c41b381d2) (q (ReplayFast.packedGroup 6 0x441c14b8e2f11761bd443883b9059a06dc07b80c290b30bb487648479c0239546cc83b88de70c4c7e38f9300360b943c586f32671211613780510066265c12092a7033e024410e88a710623d64b4b4837852e27cc85b45b180c64a1212dd6bf216e512c154961b1fa2096c88282950e7a229c92c819308e243d212dce550b7a1bac2d892b104b613641048c5e9047545c4b4481f822e1682362c679207e1b1414e8db68197045c06547f188de1fc23d8c2b30552398485b43c9a1560f243d8903f103e1214877481f84d250a23d8d0ab079200cc134867b114e497430587b1220e203404190ee901b11b487a845b8cee02742a7839308b612042c291008f6342ac1e4803304d219ec45689031cca120c87743c9a1560f2481f82a3220e1bbc24190ef10b24a8c57e43c9a156182c0198269009e18bc24290ef1cca0f2447d890511fa1ec486d48058906149c0398c5f0dd2149c72a888f13911fce0ef8076816f4e7451b9641016d1fa6270881310361a4440f47b1a49a219c4ed478990861e520c5c56b031622423a9cdeb0599199630c962f0d961992394c7290df21fca0ebcb3b0f62075a213c2c3157d0fbe21f83ee879f069ca658753010a08a40d383cf008616842134777856a178a3a9c553058604b2369d293013a500a365c7890eee2a82335c26d1625123e15b86ca840f080c103848e8c57137c62f45cb810a0d8a1afc085098a0d7c5b4449f84ee127a28bc039052a54ea248c491144d104621b8a268743316461c435f98c631847018c5c864b021499b88470599056e0ad80b08487202c18b82dc84034bfc9d88d88825b1dac6e9407f968a2cfc2948b4280f7045c7f3807b221a01fc8b0824325a244f417790b280ff01fc121807b221a09bc100407f80a200cc121808501ee01fc433896b025a459c3058e19049b1d641b1412d848601ec096910c8487451c17b90b2840304b48b3407b822e03dc7f3803304c608048a3807b22ba090c433890502222b1482b4243809e03dc03f407b848622b4432807a8487098c1214201849a0802121c48520ae367c24191688403090c8b583250402459a192cfe704c600cc027808501ee0c92126cfe704c600cc027808501ee09348b3832580fe2174433924d12d638842ad830729f909363c2824c84030c94100915c849b00cc02780f704c601fc42e924d010a13149618627049a0c1c1af4325864a045c7f34325a21a185407b8afa84031314460843d2c4104b62628639258604b48b5415f80e6344a03dc07b216504b618190b281e310bcb4140a3822e10e4b16409f813e444c051826304ca3fcc2de91a2814703c44568903025a057c05191a50402184407888ab1096229c92e846d090246548cf809d24b6153c2c2968e8147120c051919101e222b40ccc903158903c604f80f1234606648348d9f234a186420880850a2e460c1d0913f04721a1419285ca874306648348d9f234a49e41d04517882212fc07891a3065a027c8898411022e3fcc02780f7033241a46cf91a50c321bd43348a7b0c4e464cb468c7110ba1b5c483924d12fa491446b9472882306648348d9f2bfa46920ccc0f116ba468a078c1990402464428b906901e210447f940f182223b2c02188052c3603c48d282a1231a4e9453f82cc8a2f0664100919105464694208961b1fe51046020860b252223f4426890510ce23ec926809f222618bc02783c91c42274c8c14201890a41a4151848323490666305830b139e46440afc48520d101be037866a8263018c2ef409f813e468c09885bd1fe504c609890690da6027c37a91a2823b1bac30c8a47023904c604f82012345028e2459068813f178c159913f0a2e41a420881311fe609bc2f182b3227e0aa439e88a724b2064c8ca85170c163b347648471234a19e413e80070146027c4cb8199043a431c0af947a8a2f04c47f9826f0c16178c159913f052a273c45388ad24b2240c3158753234904c62f182b3227e0ae41548ecb00c61fa440280d920d2398428b88bb250a240c022812d9cf6464206cc063046e010c24b810b02f606040788131025a0362402d18305ee431a3f4d61b2349145e01c860b1cc222ec4819291087e464204cc93303ee026428b40918c1609bc048873c8ea739941d04411852e122c8d24201882208048d2862b1176240c37a8e7b23221b6621e8662882353c410091a5006603dc1518411018e21a492c85e30c570aa415986d88823027404d862b2329080631c8ecb0dd6047430c86690ea61fa41359183082212fc11b82c7057608023f4d429087a46423a9c2950bd644fa386c44518bd18ae315913e8db3398489f43a189064642078ca211719032e35480f08157026c45c886d109638bc06583a1015512960e984a51b311b2602193a5140a042421346c7a52226043a946c5807e00ec81f41a383ca0f72038c205034601c2361c7ad2a0515de2bb81de8d8302dc3f846638c3a11022f4cb3b0bd119862b9847303b11956348872e8c43010c08684268bd32ae40ec456f8f960b222b4c9492521157e51287e68aaf2aa46ec454f807254544e741abac4609b40d545459fb614ae0e480768a3b2e641c88e7689c7121c310861f0a0d137e0428358898f045c62f449f9c5a1fa224ec5e90bca157a20cc1e129a651a21e6c7ef28e2596a1d4c2710add0cde04282cc848b) (ReplayFast.packedGroup 6 0x2522c7c04f04d2553214dc69318f60a6c152902c8b0b0c64544452b854226ca290c9c51179147e945889f217e54ea28ec0450b6114669998b2a89c317b434d85190fd9123e18995b488ef4fec93882e0852318441484207840a081a231c689091d03ce07986c087df004c270421990320862121c81b04850f4e08b83ee872710cc1c943bf8ea2205a1bfc5390b1d0d2608b8cde828713140a1430d844e170c5b080851cd90ade53785068507154c3ab42738c0a171212ac46d15d908e611b8254846712fc4f6422f8f56262a0bac34902e9086638d837e842b17b42318ab482430484a4a41b3842a085c10c8b1c8287045ca848143010a06cc2f182b718be0d641b1874b14aa08ba0d9c1b3028618aa0d9c239036608cc3568a9704e611c4342934f03f6121c5ee8e8509060564a848143010a317c1b1883d167909ce2f19509010a1a1411c82b705662aec1958363107a29f43d68459004211e2119c143045f138c0b04143898612fc0a184771049050e0a185e305660adc1e984770a4e02143498117061a0a0c13987d5077e1e3cafc823316c212cc11743bf8286178c1e982b70566045c14182730faa0c3423b8527010a1a4c2618b61096608bc5ec96168507178c08b82b30b960a0a186c5e307a60adc1598143022e1eb4139808506c6178c1e982b70566050c08b87ad04e60a0e28a8fd484e713645298fd48287045c2438477010a178c2618685061a0acc29382730d26050c7ed8283153a0efc28f851d16c24cbc41c8c8b17b64f84a678c830dfa315228fc9b118f90efe0428b61077e1476259835e877f4cbc41c939119162f6c5b888f127c2533c9f181411262320c62a87f91bf90a0e622929b2bdd050e2618477028612fc2b54143890e11dc04285e309862d84342830d0566149c3498143096611c436e83bf0a39050e2438477010a178c2618b610a4e1a4c1418459272a0d7c0a18c9d190e4e9c63b428385062f4425f8ae88a3b08bcafc4143982a28ac0a183ad1891139626c92b0893b33cc74190770386435223bc68508ee2ae42d589b888ef08ac34280d10b564c420d9c1170c3e0214342823902c21ccc23b81b3056e368a0d9c685269e11dc699861f02c254240d987130232147223bc4770c3e058439987d90f9e542404286850472139462f84bf0b4d11de15b85e288b7149c9e344238a42147c31f842282e3087c1d2937b02e10f2611489be84d703fc43f89d6833b067441988351a0d06766a0883b1a15043e2a9809281cf00dc94889051112065c005813a81b30674883810f21de0f2481f808301b244142de80e71fa103660ce9107021e43bc1e4903f0106036413782651fa242ac441810f21de09ac0ce91070c1e0f2481f929111f649643d843c9833a441c08790ef01b20f242de8fd101ce50a441b90ab059a03dc57e43c9a20a03641e495cd1fa10f260ce9107021e43bc13783c9106e50a2135c10f008243ba073c26304d642ac07390da83c7013c01a860f1cca09a431788fb22be55340f18921249a1b4410e8fa91c410e4e250929c85171b2c496419dabfa045c7e8828b033a4412145c3672bfa044481f81171fa203dc08790ef0c2e036472a8619100a110487d90ab0cca098c24384b30d4e52e414590b708ee1f5424784d886cf12fcafe425b8e1a11020cec48b207e043c87783c904de096ca1482951cbe0b9c85b819d013d0a2e880903f21da077c14f852a833b0acc145410f821e10f423690f5090244042419107090a40fc0ce89ff0521067608785bd1fa2187406c8263088242aa087c19d021e11b487a410f8906441c0878d9f114e497415191050c16116a087c10f1fa210fc08b8366852302746cf829113c90d9e0878fd1220a099446890aa852319dc151854f0b0a0e4a087c10f0906441a12dc60b0792036412d90f1108a0a542f590b6821f121481f910505461814137873d114e497440640d98dde441c1b390b70cf2043c06c8fd10d9a0a5c14843678dde441c06c8fd10d9a1bd488283c92d7e43c441b8090833b121481f410f821e03641378fd081b3036403290f106ce120c2de910501b2018c855826500ca43c431680490c161b34883865d207e00e40f982a3033a19e433b82a90939197606c806521e212141b340d9903e036487888a906cd127685b8ee921e9036626280d9207e0476021965881b30364366811d21de11b424190f513d6441a08ec0d9023a40fc02180410b7a44143668a231606189c855881f2c8e4eba08ec0d90106047206cc5bd220a182c26286cd1caa09b413286a921b642ac87792d10c865afc591961b216e0364362910686cf43bc2de91050c161b341b388232aa50d9e2de9105080e1314136826521b642ac0318b0d1482207c049808f275205ec2918e550dee367208ec6ef220d043e37a910481cf178c37a80e706ca1a8c2de8fd11caa0acc15d90b70de6027c1b390ed021e441c166803313fe03dc72a83b907762e2c3dd9405207d043e31c82370239039e72a80e7220e18642f182bb0cba211a073c5e31caa0acc15d82b9108e42dc363903f0cba127470082cd010a043c2e583590f16039a32ec639046e199c334865d04111b1e05d85bd1c5e22ec37a89030db243bc30786c6908f0acc85b82b905761a8c31c82a91caa1bcc04f8847207e216404d85bd1fa200bc00e8e55023a)))) (q (q (ReplayFast.packedGroup 6 0x195e3148d988c8718a434546358c523622318c629154517c63148a548b8318a45f341058c520412141c6290505163e3148a948afb18a44c2417d8c5205f22bcc62914d1150e3148a608a5b18a449545178c52266a280c6290b81040e3148102819b18a406640bd8c5202f2117c629045d0036314800c89b318a42be44a98c52150a253c62909b10616314818485cb18a417244798c5211e2054c6290151112e314844a84ef18a413b41298c5204a2030c62900c1084e3148212841318a410440e18c520382182c19b060911fe3148a7488730ef404c442ba8ee13742bc44138c520b0c94f82130e5d0fa603285de87c7480c80591ef1d3e24821e8d42921950e4e17c80d885d732640608c0082c72cec3dc412b82564cfa057cdc526920d5c04280af05d60f8c3c1877d031e1124314808f05c611e458680a0815f02bc1ab874b010a058c5f082cc82c737143a5808505864cd41e840afa6920b6c1c98dc506ae0b0c39a855307c618e40b185ed0f961a249fa80af25e50f8e2a983570e96021431a41638c5218e4536816287a30fa4166439386ae1d2c1c983cf26d20f0a1c9c54107750d9e1e783ba866b09442f142eb8e960d5c04282cd0aa61e2206dc0db21d10b5e6dc8c5a858b204c538429b977a2e5213dcfc504c64132139c60b1c29099e29e874928ed091631486c8846301141f1421984622922099c4810a01039e0e280e68133022c86e848501b643a404590dd206202640658fca813301cc06d90e90116437421e8099177e1bd433140998116437404c848121cd026604590dd0132091487540db8116437404c90eb0c8e036c74e813321ce08648188245852211b487042198116121486e41338116120486e40db81164374133809921d612142368481087e40c487090e70522099446890a68117036c7e5813300c60264875808b05460a5c8188ab12161022e314821921d2036c7e5813300c6099ca14826d21920914159808b1d51091610c90e9048a437c139942904da432404c90eb0c1e010494888fb24b217c42f2862d01b63f2c09983e1216219e44da87bb1ee21c8c06c873904f6125c239835721c253b4154819284f742c404c90eb2062132c7304273843243a412290df0c5a036c7e58133275e0aa415990b1013243ac33c8041043243a406d8fcb0266018c30783e1252250a447d826d24b23dc4864827b1c520b5c85d425b8c1e55140c9424581b63f2c0998267013243ac321944b08660e4cb2c96832d7e0aa48708043092a42c414d905e8433036c2de8fca8267429c04c90eb0266437c10c90e904870994318805b0082183c1f08e7b16063e04a1488fb0d2a0a5c483924d114a259c209925f24fa4ff419a82d3028e57046fc4219a14e04cc86f80db1f9639ec47d8907176e1254133845308921bd47528245099904ce020809921d6183c09990e904324a42099c0db1f9610cc853809921d6099c13280830265086647d925d214e036c7e58267013243ac162863708724be4049808f2c5a053c24a80432062020c744826121c2432425384a90302086432c8e00843318a410c824305d60f42099d031008658b206dc03500e60264875860f06ce43a474e808308560a5c8588e6511f6241447e8907249a219c426827321ca096c86f96bf214e2c0c2c7875d0266036c971821d279603f2139c36721d2399447e884d00e63a7404c90eb08560a5c8588083206200d4133852708fe429c15988b5058e1b3413986570f761d643928ef701b111fe73288fd109a23ec30783e1160618bc0f1855b0d2a1c82215c36700e63a74a1443678dea099c16642d5852e36fa134c61d0c6e10ac3344267813243ac08890310546045c7e5826721ba183c26280f701060b545df809b0bd642c2133c267022240c408b8fcb005e03dc04c90eb08da120487090e70cee048c434887324ba25d46b989a321c613cc06c4267822240c404c82a321d502661b38098827f2f04613409981323f2c2459031007204fc874860b04ce09948538063250a00440228eb121ba42c4948890510e6145c07b95fc84cf099c2459031027e43a407b81432bae42c2133c48b2062561c67840998132122c8184099890604fc87490dd04de01cc377942901320a5457e90b1214e050c931425ba9f63c2c2968e18827f1bac0448fcb0c32120c86e85e305521b04864825b18be429c222851504ce29ec3c190df01b2184c45940999f9609bc09f8099214d04fe07b848b20620a5485886ef24c502667e58e65120a22bc39e8b3111fa213443388fb24ba493430486931c4e38ac02782691c421d742ad8afd026620c43a0813f0552036c04c86d50d8a40c423f942f21c2548c85846c5852a230a04cc21d106223ec48394fb1d1e505429694b50132260a360c62906ce1bac4e494ab1566223a354c34519451a8e259882a8d0b14f4b6d46678a162e8a0d9c1b3164e2c6a332c2050352033232ec7d10fb608421e2c3c50f3112e625c90a48a5714ac8f9463f87fa13320e1c1c321d640f40e490fe80fb00bc0b4807c8c5719f496a92531ae5030e0e2902480fb18ac03e8007001221bc061462b90c62184442886d2d6a04ea2e2c4451e4509a6134915e838717140e381c32135171684481c5241516c62d881c7038a421a2d8ce0f2411169eb3d8b28885b01443b443e380ca10b4942409587c6) (ReplayFast.packedGroup 6 0x10420a84731ecd028e30c8613012e01bc37d803f0ad2370402182f31f4a112417d8f910c0e028a17dc09700de00fc2b4861305e63e941a482f71ddd0bce021806f007e15a404b82f31f1e3e447ab844700ca02340c382fb1ddd1f3e2b48e508df7025c728806f008215a230cc0e700821862309c613022201443e7461381ce014437d88048ad3184c2b446fb806a1bea402c1111bcd1bee088861980de184c02880971c0a37ec2b4c5692d59183601a803f1b0d13a62dc85b70b6614cc49b893b120e240430c40a381463d5a20ac7bd2d4d039e028809700de12242378e051bce37bcb53925d11f649d46e6405180de014430680e700765aac94894091202252cb5684151ebe11bc7bd441581ce01bc028860d28121054274846f1c7113a601d860d252224044a596ad11f6496417f82f11e0a3af492186fb06ca38bc74a4415860601ba073c06f01ce105423683031c7110560738f1b00a201bc20a8f1f1a3211bc794441588de3ca4b56894b12e20bfc4a282f11df23a2c37d8eaa81cf01bc02885b91d1224644a596ad082a3ca422780bb012e16d42d98a6b0b56164c2cf8d651862353c25884b301ce332a20ac4810b723a2448c894b2d5a0c0c72241c78b7216dc20a40e78d3203045a94051812e0144799846d1ede027404b80511e6601bc2dc85b508ae2464428894b2d5e3e0c72881c709de3e72028c051012e01bc309803b01ce3e4417994091f4a3dbc3038f5709d25b0c7c14607812e01bc2db85b31cba23ec480890712761ee42998dc102ba4db2274c5b90b6a18dc250841f02c3137469240e7807601bc309809701ce4d847c140e7812e13a404b806f0b6a16ccb6289011296162c0e28e5080a3025c40280510876111421784471e663c5479688171b410146402809700de01447c88f33085210f421f8f571f4a3704a8986070ebe241c4b2826f1c310146402806f0b7216dc0738161103210f421f8f511b760144207890b122e3a242368f6a90330c0c7184161885210c479640e782c210a4073416180de201440c875f0b7216dc2d981611e2a14c449b925d1d1211b479f416190321d7c2db85b302c120667918429087e3d1c6d98817aa262444406c8af05461cf2402c80d100a01bc01d8097102e3e3c7ab48178c26502401d83fb11f62404483894b2a263cfc23796ad1e992036402803b012e203422284471ea23e946dd83fb252e1ee2406c3f101cf16e42da85b3097612b40738d4e900b01bc30994090076025c218842f1cba20144808fa51ed6252cb56846f1f3120160378613281200ec04b8e5d05e624047c88f6312965ab42378f888fb713746a6416193f2544a04bc48302c2025c718416182c201bc3099409012e122c6e647cf822e360230cc565081d058604b84711c71025e2418471091601bc2da85b3012e058440242f38b6e16cc3e7416180de122c238848302c2181c04b94091019071e2da85b32d39025e2dc85b50b66379c6f7848724ea37ec47d890124ba252c6aa845708aa162c6ea80970ce2071c1478de106de0bcc6ed41618fb6379c6f78dff0c321ba424392751bf623ec480925d129635543cc8dd50f7605823edc5b50b661f6c402cf1b090e49d47b3880512011f6e3ed880d8b6a16cc24396a32d7a3ca2402c1c52d751f6e30994088fa34a5ca8947cf916239723d8c1c9032d1e662da85b30b1101be0378faf09063ce43cc8f730916382cb51925d15011e6603784711f5d039ea098d4c80df039c3d88f3900de3d6c7cf87b880df1e6470587b11e72039c30880832812098c1378f731cfa01bc7d547b98b7216dcb4947b18f62121470547b18f723eac21e861d0f62039c2dc8e89123a1bd422088af1d7e39f23dcc2a301ce16e439e88a724ba3a243d8c46d1ee5039e6e381171b8e039c7d580cb1e721e6470585b70b66114c0ae87b11f2a4dc473547b186923bcc17b80d881cf1e6470580e71e7210fc240846d1f423dcc14882650f61039e3cc8e0b0c22039c7d0846f28123dca073c7991c160a8c3088dcb02ba039c06c47b191a239f23ccc799090a3ce23ccc78f08e63dca3c7c5b90b6a19dc22a925d11f639ea127c117049e021425f833c80f7026c04e807a849f1e3c2f1824f0456044416185ab28b226fa3c7c111010a0cb4a268c5f097e130c2ac85ab1b6a0c02138c2710d1506ee04284c5171e335c0dd4789844658f23bed38d05951da635993ba8ebb16bc59c4757862a040a3a8c4c50cd91d0634c93728843108420f801b086e531a32ac2110ca91c8ea03864509c11c8615d82c88dd71bac3f7471b854628fa379c6f301b20bbc04f46f385e2277a375cdcf0fcd030e7e780c31f8518ae85790d521a240bc31590ce8db3235418190af052a40ba36ac0b128e119ae632966f19110f6e33283da850f2c4c33582868d97098413691388ccb0984136904a8c5318a433244e58c5213922c2c6290b090f1631483c489c318a427040eb8c5203aa0adc62902b50a2e314828a894b18a425240b18c5202c2310c6290c410ea631483a8840318a410043b18c520ec229ac6290a690e463148390893f18a424f46c98c52369a059c62901651b1e3148d948d8b18a472746c18c523a8a31ec6290c7911463148450856f18a415b41d18c520742345c62916ed08ce31482328d1318a460341898c52062232cc6291b05)) (q (ReplayFast.packedGroup 6 0x115c6d581391cd111a6088806e88b300cc1318240810f021c1a981e91e3e105620a8f5f0f1e106e037848b1f051056239806e877f1e0c473434980de122c2398f332d4e3c6a0f4c4ed00a1021e0378485010d023627c8050810f021c718808d010e3c8cb4d8927121207a404680871e46171422382f283d3071c73185b903d23cb41a48e8f1b42061c1bfc2f71da507a6028861b03d10d260e38e6300de16e47968e8f092e3682046c08700de16dc2d98349124e242449c81c706a638c473180e71b4214cca898043021a018c0ae8f2d089202321a9c48500dd0d26043969b00de0bee2428e3083eb388470840878b7216d42db81f509ae1354002808683eb16e42db892710a22424480840d081e17542b241ef8bb24a420f4c783267904fe245806e8273112409840ff889207d2043c0090bb2552c207406f827e11bc09c806f03d203fc09c84af010e16e42db8d2283d304e425780870b7216d46924087897604e2037c06f010e00ec2da85b3069207a40f781c50b16252c5da41ef8272149c09f808700a21c7c71a84a1085e3c1c23883531c2239446c381e31c9614e4b6941e980de021c09f805103de07a472584711ca239ac17d88fa83d301bc04385b50b6607a21a9c447027204fc250853929e90d26722813f010e01bc02884ed1ef65a6c42889011cd611c47ce42fb920e1ee40e38d871cb238420f7c0870c1201bc01d87d1252104fe037813f2d46497447d8e7b010d04fe09f808700de16d42d98f671c7207a60e2858b12963f7209fc59f027316d42d9813903d230c42dc8d4f00de12cc5a680c1199504e62c98139098a07a403785b90b6612c409f4139810e0fc4028813905f64e54256845f0966124c161861f031215eca248575040a116438887ff09560d2426e87fd03de16dc2d98cff2d6e2d2c6ae80f3287233521a4c61f0fb21a9c26c85ec85f704e40f4806f0b7216cc6138d5106a611c417d829d0fb60d246874353810e0fc4028849303121f6c2ba4139827216e42d984b319850d262dc85b303d2309c3fe94d3130e33f209cc08707e201442db85b30272133422f8493198a06249d041398b7216cc09c42fb80de39440e28f9c83d301440f484b105f6121c0ef83491ce2216a1a4c05105f6121c0ef87e3071a1a4c0f484b10e3e200c3fe85b50fee16cc6b08d650f8a269c4bf8b7519950bee2d581e9095a021c1f885b50b66124c22f8d3683d30bec2da85b30b72353c6a6808707e2014438f880103d211bc0ef9317071a2ecc68784dd09fe149c29e8d5306a63a0217dc5b50b6616e46a781a91a9a166cb6840f19bb203c493840ff86fe202c07f422d898216cc2dc84b1097a349a0fac6390dd257d207fc8090855021e04384ad077e01bc1a48087045a0bec71880510e3e20042dc85b503d207d43fb85b31a9e10545a4859b03be4c5c1c68bb31a1e58fc47a887d01fe05a40b38f231d025b1a20ac06f0692021c17d85b50b660efc2dc8d4f035238c40288085022e2a1c5d98da102d213dc79143bf8976021a17dce31097616e42d984ad184e07142dc85b31e5216d42c98d4e845b021c25d84ee810f16e42db85b3010e34bc075c4af1a45021e1a48e3100de021c0758f29038a0bea075c59f0b6a16cc2c98d36810f16d42d980870b46165c69b4087869201442dc85b50b66021c0758d371a4e2b646ee81a90942106c341849281d716e42da80ea810f16e42da808701d708b40ec81a9095e3492043c3491e2a36d403780510b7216d40fa87f70b6634dc6938ad91bba06a498b80eb174e2d0c6838893010e187c30d8f331e5a201c6cf408788d217bc1df84ed010d0d2602885b90b6a16dc2d98623069210542bf846d096a15a469b8d271a5e2b646ee81a908d21ffc0ec841b1aed15a62bf8db500a210a421d8a0d09df12b46a644b5869236d42dc85b50b6e08b40ec81a909de10a421d84b52986536c6a544ef80a216d42db8d2d09e613e49c292ae882b014427d8349036e01bc7228037090611b47ce8f6705465a8c936950e869301bc23684810692105217dc5b90b660bec25d84ad184d1056240846d1c8a38e4b51891910a224ec4a580510c4616d42db85b309e613e42c48e3d1c821eec26a85310df21d6439c434980a213cc1fe82fb038a3dec7b392552d350bee2dc85b3182e12bc60e42f3aa261ee46dd406f80de3732092c5b70b6614cc49d8fdc81471c240928da880df01442dc85b50146379c01f82f31c0a11c46f7806f1bee13b46f9969b1252214448b890108aa175c948406f85e638140518de7007e01bc6fd80510b6e16cc29384ff0e2223e4480893b129614c43cc87590f7651d2179c0a31bce00fc02885b70b660fec47d8901124a24ecb4d8df309da37dc29980510146379c01f83fb11f62494b4d8df309da37dc0ae81691b963602051c05109e637ccb4d8929122e11b46f796a70906381204bc7d11d8501be243846f1c0a10546f7405180a20bcc04b8e05014601bc17d8df309de37ecb4c846d1bdd0bee02882f31b9a01bc2da926f1252245c028809705e63814051846d2d4e37ba179c4850145039e2db85b302d224343dc40a381ce0bcc051803500de0c0c04b806f0f9e3912179c06f00a2379c04b8f3301ce0bca051c0e700a2025c03780a31bce3ccc179cf292d3211cc78d40a38c32039c04b80a31f3a) (q (ReplayFast.packedGroup 6 0x4f41b782c90fba1f4c23e823b0e5e1f342398690827b09343ee823b0416058409e86bb0e5d082e07a824d0f4608ec38982e106de11cc10542118fba1f4c11d8211063e190c397424d8e2603d43d182e2845b084496241f58f064ce20eec7ff08c22a0a07ac0f508e607d41db80f5261e1c4c171802105be1f94a70857703fa128c0b0831f0ea503d60fa83b70fba1f4c07a8535059a1c4c11d8cda81eb1c4c0fa83b705be0b8c0a8801b0042077432b822d02c20ca415d82bd096203d2116c1f5076e1c4c171802105be05440ee865703fe08ec105c73714ad07fe15a828883bb07d41db87130fca0b8c009801b04760f2416f81510e6e07fc18f82cd03ba317c27c811283ff1c4c11d816106521d0c39041f58e6e07d20fbc31f0c82097400d82e483eb0b3441f85ad0d86541c2d682cd107e1b0c51994c10e2608eca0384e10e661a2c1148363066a0ca20f7c48b0fc61f840ef41e9855200743e541cf86b20944460400180024b4a0e3c00124c1068600094e6830f00040fb416f800225820b5c00112b905863ee87d301c104fe71985a4816308a405880ee82731eb4ab84125962a0f6405781ff18760cbc61b411d8a02097208dca250c6904362ac86f081d70c444fb899d1a1a2cdca3689e312a207b4a11405d874e131402e8d43168630746838cb7018220bca7280dd01b712c4693405d874e131402e8587197a2d1c68680c11076539406e84b11a5501761d3856b00ee302c611830d1d3223d443e80db11da237c64e857f098a0f0c02e80eb015e533472b40eb80ee1314594841917fa5b3c17582d12ada1bbc14e918a80bb308c2b5896f0f921c944758c190d021bf402e40db898a2ca4a0b80978962305a046d639010e0c3404693d718150236b1c808d197a2674686408da8da25444aa92cd10f63c9c0f6808d01fa2cd2046c99d13c62cda043cd43168630746838cb7105e270c0f68d1c81031ccc38788150eea1e1c26282c3097a12140468087041628cc2f987a301020592043c6ef090a13fc42184c5058611cc2608097092e036c040808681b7205442180070709021e90b8815065a0b0c97488110afa139c11a811b074606dc06d80870535025e40a8c4a811b1dd432c86c7116a1912043c52b14760e7c0b484c88103001c3d7406f979a2ba2028c26f1f91002e60788988013034c0678e1309fe490c097837d0ca5001e2f18ca106b1001624f8e008007073c25240018002000c218863700a2186c1168668800300040028f4700a20584000806f090a3c5473d88fb124a5a6c71a4003800201bc001811d0002000c71a800100063d440028f4701d6014409281608007000c0758005000e02340058f8d00de11cc004400b8006002c77582f71c95002e217808d000e000c07585b904de025c004c26f006a16e42da85b7010e399447d890511fa49744928867109a135c26a800b001217842ee808108ba4c2c1a68ed8812f128463440879ebe021c20d408d800a03ac0398003011a06842e38fd4811b000c00285b7011a3b8c217851b18d50236002805109da05ba003c007011a04fc001c097000e023471881e91e3e000cb4d409781d6001404b8f8d021a00147bb81251c8104360028e41000a399447d82ef249a3adc0f085bf060e3884737409780a2025c72596a109da3dfa04bc0eb03d21054092809681d70014028813902d603ac6d98d871cf623ec492969b09da36ba075c0eb00de00140008f47021a111c9d4416b8272001403780510b6a05ac77184731db2388c24584ed1dde3b74204969a82d705ac17b8d8682df0bdc720416b800203ac17b8e3482c313b47a140eb81d601ba09cc00100de0144003813909f23c5408680a3030e04fe1bf8e308273001c02884f91b410496b4f8e64800f001403784851e45001609280050272001c17b8d96800f04e40038125027e01446dd84310191001e0928005000e00fc2db85b309a60584480815d02d205ac49d8d97049a14c20b0c005000e00fc2db85b326e2134a09fc00102723694092c007024a05746e54139800a001c0b48124800f00040378007023b121478a400786a601bc0038da101d7043408e400786a6001c1a440e7852e1cf2003c00502d216dc2d996a512310016037800505f5000e0018928800b001c25d8007000238d420b8005095a1f6a043d52712265a9a003c0870b6a16dc2d98d2f000e34da043c5b90b6e03ac00285b90b6a12bc0b0400789ba0016000806f0b6a16dc2d98e3d1c6a11a400380a302ba021c29980050e2a24da003ce3d000238d42db85b30c1a039c7258007086228a429840e79b0e183471e8087012e05bc71140a388660194ade409780a216d42db8e6511f6493449284d70146046c70d95b5060e0c4c0fa40878b6e16cc29980078b6a16dc49b893b124a24040f784d48003025c003860d0002021c179890711f64a443048f8d1c96039c6dd40978002025c72580071f3e544a04bc0070002021c09c80971f1904e60038097000201bc30b8e7b09d223ec0ae8907038e125c73a400786a6000479695131216000e48b83488003021c1a9806f00023c8c1a489151212071c7318e3101ce04e46d0400180de11cc09f8001120e23ec003890b122e16e42da80030bae1152003cc2d1edd000603784730b7216d42db87b9038e103c20680070002175494888fb24ba) (ReplayFast.packedGroup 6 0x32a45bf83450049001e47b816e8007002403580030dea01a43c38733097a130424484c5058602ec37385430016001c096805d0119001e2f182b9098a001c9aa806700d9002e2a187870eea1ccc262800a80db1cd4040400b865a0b0c005828f2c72034c067957b025a0b0c1ac8adf1c26055407995f8801301ac242800880d712f409886e7008601a425e84c500d6023c640406b9086131409780ad00860b0c049808f0c020f3c0588af30cb21dcc5094069897a122424280031086131416186e700d2010c0498a050bbe035430089bb00be08a456586290a0901a62428069001300240894069800612142448473098212f437a85e30dce01a42a486ef1086131416186250a9a01b40358aff0ea63634360820503fa0eec1d181db031501ae16182770bda01ac142853480db1bbc42182c30c4a15342f185491c020eec0f4828510be3632035c2c310260b145794069890a11cc26086f50dce210c37784c50c4a178c15c82b315fe038403480af06320c4c0338e0080d3210c37a86ef090a189423985e305662bfc50f879080cf195c3d18235159602a41bc8aab0369002637a86e70dee000c242848908e6130425e800880371aa45bc4009898a0024512811b001e006400d80d527460ada004c7590d9a1ccc03480670c6a177c100825d0a4e154c3138b6500122b9c3a68aa71b2226ac58c406780c6317c00d82dd00ce018c03587350e661c7c2938773095213b405e85ef04a622d40b286dd00da195c051406dab9201b20b2c4c50c7a37d424640bd85862a7c1dd800880d31cd4399874b271a154c24b8068814750b413a806d8ad60c8c6368c6f17aa4fbc63a40698e964e3429382c300120eec2f18ca1153d0026b1c806e8007000c29e80a300061e1c2428489096211cc26084bd001209340369683083e15c4a638a1e800702f424284b1097a5a0c1418733091211cc260800901460934034806d003613141f48759181e000c246865702ca0f8c36e83a28007131425e80a309620024421823b05861cd43a1877509820934036801b083a2a7c21b848d000633b2126c3e92d063c642b38c0f065a2b9a079ca85077603cc1dc40a3897a12c4b418485098a044c97c80a329ea151c1444009897a12c4b4184850a4e002408992f90511002625e83e90a4e002405ec4bd09620932004c0bd097a12c4b4184c1090a0b0c14187750e661b9c2a1832d0a4e5a0c244848506b20a3c00485e2817b0cb429384bd09625a0c2608489090a0b0c05e82830e6604b4147c3a7186a0f0cafc4289a71a109408942838f0a4be408940bd897a12c4b418843058610d432d865f0dc64be478c96d3017a044c00d845104121ecc15b424d8dea10d211dc44b0e221af4aed42159f860a847dd42118d4a1f9a105c05f095504ce0998502817b080c0fd84b1017907a616183bb058a399a0eec4d110d2543a0c1c2f7072504f67de901720420a4480e412f815a51e2082c7310e561f2c53e40f38f4e1f5c1db87a91012205423c8021051e16343a981fd1ade076492187d3090a1412072c391171100ae04281e6801b1c4c11d87d30fba1f94a80802b020a1ccc097818301e602141ae8a35062a040c00683ff150e0ee416c80e502321b22006c44d09b20032079c18300561f943f180f3027a38720c1c12f0056317a09ec12f0e661cdc082802b0fca1f8c389823b062e0d8c0b080850f9a1d0cac1813d01e6113431d8998825f1f9401587e3022e03cc70e95bb05b20dbc39b87dd0fa61c4c11d85e308fa07a40b08755063e230410a8164801b045c2268119020e12dc006908b159504163f287e30fa62c2c389812f256a00aca8087e50fc63874079808506ba0412097c18302c20c8418b802b0e2654043f1812f020a03ca097c1830e2605841908317005654040978105820a317a097c7e3027a1f9401595bb06de060c0b08317025e1c7c378955506962b4c0c2cb351966328c65d88212939060e2f1823b0f9904be01587130fba1f4c72d84d90eaa058411d87e32a021f9439b87cd08261ffc05e81190591011e5858558805700ac0c187132a0204bc08c8107086e2b2c364832102c212fc0ac8085098a0cec26194870ab100ae3f1813d0306149c38995010fba00ac00984371afa011c05781852aaa15441a58ad3193d011e7b687e3005604f40798046830b1b140c286e70579060e38982e100261f8c01582e1025f0464083868880571cdc3ee87d30e2608ec097802b03060fe2015c23b0e2600ac0c1c743059900ae07a83b90fca04f407984930fba04bc11d87d31506119c0b08755062e1c4ca8084ed24ce077423a82110b420b64329802b05921304089855903060182097c5a101e604f43f284930e2654043ee87d32a0e0b8420c836f0042128c0b084a9025e12c4166412f89260084251801b08d617bc52f82830a720d7472984cd04ba044a079c0f301ea0ee2093d1d723b641d414891c681e7082c16c873306b604f410582d901e604bc093836f06ca1f9407a873309f2006c62f843f1ca65554258846d0846093403b8c95104218ac8eb81c520e9093619f8ad281e71f94105836f0c4604f411d84f90026591423689990c7e1fa407986a28417188c389823b049a15bc38982e106de188c11d820a849b1c4c170836f0c4608ec3a1820b82c211b452b413d849a1c4c07a87a305c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2424a968329ea12e435b8b4f03e502ae01d87bc8153027401d860f07f6065c47d890524ba21ccb478e890246066c24c8894806b1bd40448fc901220fc401a409181760fc402890c901223f240558449022e1bd42299497059602a4063850d144e1ccc1d340c78fe21742054d6150c3602a2055c0911f924324152803b0c1e014473d942905da23fc25c8a27217202ac08b8713215e0acc9d785e50c82197427b877d0e7102460288091016311bc8674091a1920a94307809d0cee065c1d9836c80a302c40288091219a031c0738fc901fe0da424940e7818e02c4817805102ca00d40a840c7816240bc02890cb02ca435c0638e3b1f91031e04890cd016240bc02890cb02ca03cc06380ff0162014424940c79e0e12e4a14409180a2432c30b80b1205e059406386cd098a1bbc37a90d921ae02441218e7b1f92055485240c781e602c4817816500a2432c0638fc9022e03fc86c94290c2e39ec47d88ff01524964425816f01ce12e20b7c051219639ec47d890701e6186c0f140c7a19650a4137826321ae429401a84410c36289a028c0b1205e03cc86a848321b20144148846d219d014602886f502dd014686b80c700a105be30e8441019608fa0b2c2a303164362079c0f321b205947e480b1205e317c222843b00ce435c86590af04de0a54a1440f382ca3f24058902f0546184407990cb010609bc38690d681e710f4214843b21ae433486980f31089059607f843f022e11240b290cb242e39ec0aac8fb11fe496442580e781fe4364058902f01ce06ea0a8c49d0fe5039e94182c11cc102c624290cb0162122c86c815502220104073844902ca11cc86782c724c60aa4857829704b5039e24290cb0916436473d8905115e05547e4819f21ae09bc39e80e702a1055625e80b1891602c4088816f090a432c86c8e7b120a22bc0f490d702aa3f2439e80e781ce0a848644155808659640988155219907a63c18ea481631214865804121aa436406c87c11cba23fc425850f016105be0b790d7090a432c86c811103d250a415090c9006a09147e441e982de435c0888485219639ec47d890703c6186c28341e38dea19b42208669214a18dc13190cd1f922edc9b68495142d05be24290cb21a643640f187650eb607a4324864f2852436436786cd0d2a121486590d90c1e0fcc08888fb249a0f8470f82a1052e229486490af002642e438382d302de233493190a50a4a092402982ae83d3183c1f988ff10960b5458190af13e642920f1c4852196078c00190d90c1e0fcc47e884d120a22bc088855b214a07a414b9263215d07a639e81311f91078e86c8cbb090a432c30783f311fa21342ad90a5052e06ee4f990ae833f183c7e48981120a22bc1f8803521920a8417f845901b2429430d81f518bd03fe07f819f0196432c03381e3215d03fe07f81ba83c7185c238848b0bc6433c81782a9013a19f414a827d185622ea0cfc4b90906067a0ddc9f3215e06ec245902e8377435c305848721aa0a5404d8063046e120c86587b1219206ec35686a70fbe1f5423f82bb045906ee14a809b0ada065a0cfc48b205e0f440c5c29500ce42ba0b2c433219a10fc8658155a1b2429412190d6818f436424090d508da433c21f811711a212e4148403582ca42bc0aa8035018e436201ac6f502aa03648658617006a01cc948890112c6062c161826318be0a2c85287bb0faa4ac427287590e51062e865816502aa50a424586d882cb0554865803513e64294131816500ce43620b2d0cb07f6020c482902f115e05420aac6f500e6317c3c1851481cf1c7c03990cb01ce42bc4f98c5f214a044c2938d3303c64362073c07301ce436462f81550efe1dcc377863082ab246c3f186e10dda163a073c03507f64f3c0734151a1960c2c14b80b1816242ba079c75f033d031e06c90cb052e010437982cf1cf6241447f88731096143c3e090d50a3e02f6244902e8163289c00986f28153432c06c8615144e1bcc15180a9215e0dbc98790cf1cd6027433b88ff032e212c0db86a10f761242054d0cb0546036430a8a270cf20dd43dd889f251606dc289401386de2cec0568ab70bee07fc17195010d16004c0a8810313cd028e1b383c2811b060c67c40818102093c5be40818b5e2b54399883d065a59142af93330c8e1e542938081098a023400e83ed2b0a2e3c35a81ba811b2b542d78733065a20f42af87e711920292040c83d0fce157c161888b059901b60fc84da80d744948f34067828657f2012c08506c60d643a583190be21c5a004c4c30011002e07b807b018d0026262800b004a0444672846300122db408b8c5f065a327a004cce5098a118c99a80250016044408381190c66205440d8117010a57d475280a11aea317c4518017177a137c0ab84dd02b20ea4004402580ce339401240098bfe0022034cba1174e2ea42fe8b9280cf002c2634025898a118c99a8025020e046440a8085146a137c050919d062a080c733875d1321002e67281111c0e130c00584c508c60cec29386332bea1ac4033838d144d019e08b8647098a019c66b8c9d19562bd46314067810a13145708ad315de30943cd894d1951002e042800b004a2d84262833b0222041c3ae8ddf0e2d009631984c52be9002e70384c50676289a004c6b10c8e021426284c3001232ac5c08ccf068a2682004cb61175e) (ReplayFast.packedGroup 6 0x1d8400f423fa6660a0211dc38d291a0e8a11bc2a12bb9011605d8044846b0ebc1cc42338766272a0fbc80b03ed080e101858484631d1c1e24071840601c20f1c3b703c505463998150845b00346b840f583de03d2103c1172cb107e60fc8206816708140594027804e0fba05ec4450179086ea06874e83af17a40eb42158b860e3a0d2c6cb12b105c61a2817080e30694038420b907a157a100c26504e507fe0858244816707e405940ab85ba0c7c055406b80d609b458841ed806a09b413090a8813f036404f82e90de504fe100813f2c86322209fcc4703fe170c09f8e4319222f7c1058c8d098a2ccc4f1946d03da27444a8420b827e32440ff8bdf03d2311a09fcc47027e170c10a8a4b191a07fc5ef821b045a15fc1bd86dd0dfa4e542278c7904622ccc0428c7f0b9e082c4ad423181824e249b79416845b07fc5ef899d18c9082e47b8e7918c904fe0ff8bdf18ae311c1ce8c65027e2ccc25f8c72827f170c10a81ff1d1a327445f857f06f6149c47a88f30f56248c09f845f095a082c2ba413f991a03dc2e18c790c7e04fc2664215898a2ccc0ff8bdf188e030410a8c85060a319210ac4c5166607fc5ef8c47018212c463c941710f623cc355883f0f5616643f6838d117e31920ffc1ff040232320ffc6cd03fe0b32105c4dd2be107fe6328c470b8602140ff8c910756296464e41ff810a0d8c63285c3188e082c16681ff101e327462b838d0dde078a0ffc5c304160b345998c650a4e317c03981ff1076170c04095eb12f612b463c420b810a02043358527098d080625e8c7283ff07fc11485ab188e149c6328c9d25760e34a288c5683ff3194528876b04520634196812d00e620ec4bd84b118f107d60b48b6a83d30ed410d85870d321d043fd932483c719bc26280f51581039e1a08ad302ce039a0eec21505460a7c80841bf806a0bf48d7408b85ee0bd404541bb819e284a0dcd465068a0d1c5e541b5a1360a548b841ad8a7a2772087c117021d067e01e803483371bac1e14109953a0f0c00240198f0a19b2007c019001e042408593a500c10626569848315a6066c0c48b0f0c2e00d414a914d1d82241443981c500721bbc23882cd01ee01ec062419b890e2b4a0c4cad3209e062401a830320f9062630f847120e21bbc243848320ee062483682930c2e010483587e31ab658bcac4819b252223ec92e92fd20e600d417790632a0224f42fa82330599066e2548d7109da418c3e19072833332f465b83eb194506163d082d107360daa044c08918de262463a408980f211ea022c57f038a1fca002c19b008a10fc9428483030a0014242819f0126060403084f3046213e44e38a0511a2023c31184fb03be110c2368089002a133437386f708961c8c0d688130eea15d42b58198835b363436081b4800b00140cfc0851b9500160cd8185087e022426686e70dee0f4c02f936d03020012044c4c10111066e00082f70131061621f804519ca11b40c24199a40236b4af8419781320bdc8ba418b9b7a0a846e14185a50a0194105416f831e00542868043142505260d69272824f0c341888c10803f05247fd812700c60f4c0c291db02de46e40a48ffb024e010408b82c705520acc8a5801f031611cc12d91c6831706140a48ffb024e045c0b782c70566452c15491db2372185c02090752a8a39820c2c12702923fec0b791b9022e11c44f9848b058e471c8a59075055235b40cc88ba82df1bbc26281491ff6049c03186f50dee08040b78043006a2b3418184bd0de21304258968316ce06120b7c12702923fec03184bd2509049e0b781491ff6045c2de8d392bfa049a0b7c16f02923fec08b85bd1a7246e418588ad12060104afe83fb23b505be0a48ffb022e57f456691db003e0a848d480350026209a093c48108da1214093416584522b220afc14f0a7e4fca0aacdb52639054641e838281ff2e140ef40e78e3628fc14a90b48197131413440bd894e180a055c0e106e611e2002c005144d02467e2826f2141015e6bb84cc80a70e849548c38806308941354001890212140298035000210fc08b88d10196120c1ed907b143a41dc8398303006213e483a846d20e2015c45394a711b62b4c1779063001a1c4c6be836f2a02278472940578aba0242029c0530069000601a800100a713cc05e4001806a00dc05d843f022e234406580ab018e13ec23680e7140e07140dc81bf04ae184415183e7023e3b9c88f81ab239218bca538677013a229c0f98849114a1b44367805300ae1c14380800081cf10fc27c84fb022e039c04940f38c220a8c2a740e7817627641518076818f00c41818034815700d405580bd860600c2055c0350906474c08f843f022e234489180cb23ca00dc27d84f923c2476c23681c5239a15742688881128e259409d858b0a5e156a048d25d13fa2f0c284850b092a53d48374051806e07140ee40318062400c240803523c602ac24191e90c22032c21f811711a201ac048403182be477401a80310902478c242907d00a2071423691cf2a1e21a492e892509d64754058c11f17e102ae23691ce8123121483e8051038a153a028d07d11aa0a8c03391e8806b014401a8481219500d60288035090e436201ac051017a00d486b80910153399440689048123059402880b11f92045c01a8091071a01442bf86770152433421980930156)) (q (ReplayFast.packedGroup 6 0xcb4263402580ae00642408485097e0214034807101fe12fc00c832d00ae01a43cb8085022e12cc241848100e2009451e92ff08da130c279833d0aea2aa472d8b5f2446199c9174071865a4ec497f8a7d067901a62938025804a120424284b300d2077c1c684c3010a1314144835f193a2dc463b821f274d01a601284b3098602142628b6114b6009424084850906070c1c684b309861314144835f193a1da463b40578c8e00641968057098a12fc33681170a7a317a02bc025098a0a2436b898312ae12cc25f84c3010a2b7c1af82ad18dd009600c832d090612fc08b84c50ee200642418117118e09b400cc483096612fc2618117010a131400c875900ae19b4034836119de0c4c53c81af004901a626284bf00321d6402b866d0906130c8f287930c9e0a6202bc0190eb212fc2618085098a57ac05a8025898a12fc00c87590cda120c042836323c9006600c8025098a0a2425984bf098602145b5805718b657443598c6880af087c0b6835e80331314012828900d2006424084850906130c08b808500ae191c0088b610186355c5e940578906045c813848501ee3f0c236901920561854a5c8feb013a541424089f31fbe18bc2f182a900ae030c062405790d24934124830709bd009603480190906045c02b8cef004a0fd418984de804b120c242806900ae01c4017811719de006423680f704de48dc915809d004a06dc062886924b227cc3da91731ada4b5417882a906ca097c8d040258906015c1378485022e33bc25f84b3098602145b085e305661ed4012407184de427a02bc0190906045c02b902b06063f3a02bc0690022131425f86630902120c0388263226d004630e84c5097e19a43a887790cc6174c0048481090a11b4261811700ae077c008807d87622302038c4bf001201a43a882090f3a131413487792956191c25984c3010a2d84012807d0162302c0388d0113e2160c02594991a0902c62628d0880fb02142618b61097e00243238483098a355c5168d3f19a2307c992822f1a8d0096262802504d501a624184bf022e131403491e50cc6582c07b8117097e120c240846d239a121483d806923ca131480084030c3a19a4004802f23c2130c04280350162015c0e2801f02d22d52034c11709064004242907b005e120423691cd003203dc32380690162090a034c11709061faa00cc481090a120c08b80f70032400483d91e1006a071410991e500d2093427c807d003d01a6241801904264794241848520f6045c800802f01ee00d424091e1038a11b48e6809d018a21c4456867b037e0a5c14e8ad2803312fc2428483022e0214262801901ca01a481e909f1f8609bc0fa4069897e131400c80e5090a045c91d8085098613e4240846d090612cc07b82af19de5a0c1608069204e030c80c90150c16027431682fd018a21a4435835913e649644268e5b1fd619440258d6d2bb21a5a034c4b3097e130c04284c502d209bc03442c18662440a157c4bf098a00640728085098613e456f84f3055d039627c8483022e4084919826f097e13e424180c92466121484b80f72bae45bc083811901ca36c2058c09d23c200d40e280c510d2497449284eb0162474a15ec09911d205a40ee42bb81fe0f0a157d27106b10a9605a8ce0853f12546af4053870e014a14ec00d0edd0a6e46d876703150a6604284c51a8a342438c8ba880a70ef4029429785460a5653182f705ce4312149c34506662fea11dc1111145084e2de81fd877e317c6f284bf0191047e359811e83df501c109411f90621b6a028c11f00a1079e29f84e6839f113c203849a80a7243c00240259962257c6514015abfa13140a180530bc6009400a808506c6073c2e08025098a050c02988c1010a0d641898e0083af05fc3d68a9c80a700941968ce503ae079c26282890986050c40a948d0d621a4c24381ef2b12014c27193b9052507be0f7833883cf075c0a18025102a12fc2f182bb0dbe02146e595f91c4a079c11d41d7804a12fc36f85e3057602146e581d72bf2050c08884870532151446741d78d620cb42628289097e1a4c62d961917a9009626281d702862304083802483af12fc26286b1071a0cb434981d704d64ee465141d7898a075c25f85e305761ac41c6832d0d2607f414493b918b50a4e293835e83fb12fc36f80851b96050c1ef8295119d075e068881b0772075c2f182bb1c6e137a0ebc3b9102a050c042838b0eae0d6209cc2cd01d71bbc39985ad01d61bd494f8d6904164ea43d387a9107a04e4001857703ae154c14940eb8e661bd437785ad253e35a410593a90fde1e9c999883d0272000c37381fb03fa08a41ac80eb065627cc149c5211e9e3cc2075c4790b1a0084a388752810f0e9c02e80872c2203ac4d08c0a823b0ae438e811c851f16ac0ec939b2b0d042e085812e80e30cb42598d070bf2349a02bc63700e207645438056806303743598030851711cc2554289859a12fc63842859a160eb461042839a861c6468642778d1a0e0213ac2a31d4d090e1218797027d09ce04284c5173604dc609426ba70632e2108c6bb102a20fc4fa800d0421096e9218ad6813f1bcc17c809e836313cc0d84257a6da317a00bc2130f5a0a0435d801684a72a14733424d8c8e2b4c4f981a4847f0ee411f83c2848b1bbc57f415f8352057a0dac1b5052e0a8c82d42438ec6) (q (ReplayFast.packedGroup 6 0x47a00dc221098a006c00e8021097e12cc68086b305ae335a010cd210052337200ec4bf2a81006e26f8047001600440a8801b010a1314040833305262e3c66c83af158d006e0058733107a06b40088085022204640c4815b0b520f32005c00b049e002c042801d097e006a00ec0850986002c570802100162a7408b832d0039008625f84c31a0e1314012400b898a01a425f80570042002c012c033098a0094684400b898613140058d1a804300842bf84bf00d22a7426184c525de01c40058c3280e30214261806916c22a741ea88f5112e00842bf92ef097e002c2618085098a2f146b382330b263582010c0090022044424984b300d20f0c02b88db0786004411d80211ac5015e2618069097e015a034c1110b5603fa02bc19900ed008608c8107002202141ac831507221c5c11d4011828612fc00a84c3022e02140888c5f0a4e0294008400b8986008425984c3182a02145b080570016580a02bc4c31a0d00ce0198c12808f12fc6514033897e302c651802583d23432010c6e5196d00766898c9c8033149c2228c9e8023062464f400b8d66349a004c00909f2004400580090a4e0064240848508da120c25f84c3022e0214010838d003a2b4c07381b504ea1f040128081174e149c64e8b590b0613ac75d8b96804b2f2464e8b9e80430044513401d8022002c00485270032120424284bf0986045c262838d003a0094543827715720acc0108d751faa0a2434c8adc804b1214008800b0902120c15d80211012066a010c481090612140048527096612fc2618085098a596c02384eb0cda155c5c882a4803b0044240848503f22a1ca9b809e8023178c00484f90b961dec3c68481090a120c0748119143e00441598391065636d40cd8e00802312fc241848509020064004800b1c0e13e42e58a1f0a7a1004154801d20a202dc10d82bb19421d7428b400b8012149c25f84c3024a327a004c2c3097e131c1968481090a130c08b84c5001600247df80110cc64124131960e8023002c2408117090a00247df8011004a01a425f84c7065a120c2618085029600840b4903880432eb45ad8b9307d62e9a004c011001601a43ac8401080612fc26380190902121423684c3022e02140048a3509e61ccc01080330dba282c0a4890f077a189c840908720ca420c1f286770c0a1c24a1a4033897e130c2b5402186b2233c11c856a80130044005802500d200642428483097e130c08b8085026600240a5807109ba15aa004c4c7026612fc03480090016009406580b1022e131425f80a10f161de43318019090a120c261808515be09ec3e081eb02a20dc4273802100f9004602b84c7022e002c0128069003212042428483096612fc2618085098a36d44e680330022052c03887490a465a0c4678cb5188101c60f58adf0f820242019c485045600cc03440578456120424294630016286c81c8057086e0bbc833405789021214181909c8017009400c84c3010a002c1518d8480671ccc147400b80d21d2400584010806120424284831b6a27049278523083a13cc50c80fe801700940348403097e131c240848508da120c25984c3022e02140058a350eea1e0427987330066015c5bd868502ae333405c84d903620ddc5af85ff03ae0af202bce570ad607240e286dd087100ce034800b0e661cb427984c70f021dd425f8085004a28d438f8403065a1204242846d0966130c03880330096395c1e3882f075a53bc1f588ed11de25dc3e387f90ff6015a038c06900161ccc39684f3098e1e043ba84bf010a009451a84030902121423684b3098607ac019cb7b0d0a055c23b80b909b20ddc0eb8d8a8017009403484c7090612fc2618085001200cc005878b00e201ec0f58151020e0464066813280f702d42634071898e12fc034878b01960024104802501621eec08b84bf098a35d40508663010a130c240804b1cae2b7c1d6942b02660464083848108da033436e8a8a801712fc03480090066131c08b8025065a0064240848508da120c26180850266133c91d80c300e2012c72b8adf12823f6c4f981b500f6002c434925d2d1e43cc181922880e301a4241814b097e131c19684c300e1030e03484830296009425f84c7065a130c04281eb00e330d4263806908061204242846d096612fc08b8fdb02325a0c038400980121552019c4c7004a01a400c84bf098602140838119006608243c580c31cae071409980cd01b21eac3e081ea8187131c01980b5819602c672d84de8067130c25f8483090200640348025010a052c6b480330e9210ac2b540718be634f415982028067395c0f581c50f820362012c119020e131c25f8069004a00243c5849f098e12fc01280c911c90096241806902961d6401284bf098e0064240846d0966045c04280f706b200ccb41831300e200e41518cc9016a02c46eb901a816b489c90d8d7b202d02c633b95c5024501c627988e4806702142638359060e00643088481090a11b4241811701ee303c09e82a31b3e27ec45392271c2e44c2012c0190c2212fc2638481090a11b425984c3022e021426280f71f7a42541378033085a0094b4190470c5e0d64144830728e6493445382410d32319c56e40698b96131a02bc1a102d633dc3cf86dd14110096846921b0522488200cc02500320cb425984bf0986021402b855909d6155c5c840578032) (ReplayFast.packedGroup 6 0x2ec00291ad002a483c11b80512412013c8f88073013221049018083012639ac482887311f6497401d94931d12543c0918031042e04dc7db830e80a3026400291ad002a483c01f80bb046e0112027c03f017600148d68015241e120490481df1c9a013c90887ef0f820ff4611404f800a46b400a803f0902482423691fb0132013c27991fc809f02ec0c58050807f421c239803f090a47c201fc005235a00fc2448085012200148d68015241e013c01fc489013248248ac8005235a005490791fb1e1200fc1fd88fb11fe497442595232a22158c2b08b0924b2029c307867729263a8413f81930d661efc0719251038e260c4bc8923259e237c9e282b129921c0c04a4005800a022c8f84005816602dc24284f524120014196908708da47ec5e68290816f0264002900f02ce0cb40c783fd090a1204ac385b116b502ce241920e812711bc8fd404f846e026460482f7060602cc8d692110e26013c95b8102809f0bdc8d6809322560c0c908823d090a013c8f840938626238a027c6930912482461688fb249a249404982a908e647ec042900f009e092c12385dd060e102c0f091fc812713c4056864b051a0b242a18ca71ded024600a920f090a47c4020847323f650a4a4995f90d9a17aa042c009025e302405994e31b9500b66378c5b16e631449eb4029898a0242010c4bd000e04942d58021005a13140478a05000e00a411480930c4207fc0d38084812712c40148001006a08a40ae81b70dde1b340ec93170926067c0d38573094611ac33885ef0bce17dc05e82e3242e298c34e897303ce221ca0d918f027500860148229058600842a88028810b104400e407d844a5074944402d80520b0c0168043037500b62d589d8805312f404240239a1600a46a04007804600b437a86ef000e0bdc03e40238046001c1368ae3000d024609c836680fb40ec15191028047008c0428007029a0c040134065940a51e2016c0070006009a011c0630bbe131446880630dea1bbc36680230eb2028403287b50e1626bc3169285005a2c62032c4c500c60acc5028ea88047009c003c6f5000e1314021808505861bbc0398a0503fe177c09883e90c02035457b816f00be074404884f102fa0a2c0f784c5000601f40ea8b6e800f062437780070002290a003c0650dea1bbc67089f315361b3458b83db000e00ec3ac8b18800f1bbc46d84c5140a51c41c486f701c21cec4f980b70f7612c437788db071a1bd404984c1098a1b340398001033e290c0ce807d07b606945228023078e0f5c33a8673000d02de04980b5898202c626280868143021421284b1271a151ca7a409383121bbc46d80a10002024a050c0851572532a049c6ef03121a3ca3f4091898a023c0774065898a28143778ad311b651c403284b10dee15e2042c4c5012501f609f8c6918b61edc597407b85862c042fd8601021901c62938ad11742349c29789e900b234a2034c153163d01660d48267226607ec74940579652057c5a04055817603e40ec8195030d011e6108c19183a14a4156403389623402015c3a71755009e19f832d004e1d541aa943f09622aa2013c4c5004e00ac02c819d006601cc023835118de57c47a484b118d1011e1aa833f029a0cb4019807300b2067426280270056011c293818d0452015c0808054808f01646a08033098a01cc0ce802700563d242588d2880670164262802700560cfc1aa814d065a4c7402b803301820152019c355067e0534196931d031e0d54023852700663504694884f0559016619f8355029a0cb410c405797aa0d446104027867e0d540a6832d0432342c1aa833f033a341c258832d1552340401385271cb6569a013c4c5166e0374112814d065a173c7a4895500e621ec98e802701f90156b298c3c808f12c419b403386a22ee2015cb2f06a22d12014c28527863082013ca451945009610b8223181500863b5818c803b065c17a801b85fa00d200ccd0716863504a748d2e802314fc013400b84c23f82004c00b003a00ac00580110032006c00e832d134215fcb378527097e172c9998b2b0ba6002200ec0190036002c0088117010a00740408ad516ca317c2f1874b0a4e561464e838d03ae041451c401d822e006c00c8d132cdd0026008800b0966002437587e7045603443308492803312cc0058011001216a400c85cb107a1ccc5858b3909be1bac3d487ad0bc608ac068816301d2124c27e82bf063203b200cc00b0b5212cc25f80110012130c0428ae10032007400f81110926062401086fd261d008624984750311007ea508559003d00765d88c9e80330214261801100162b842d48009107a1ccc585820b03821bac3d487ad01a2058c0c480188037130c00d84bf1a0d006e042801b097e2e4a00dc00b004216b400880210016006c399810704560024b2d87ab003a1412010c01b001616a4005883d00221ccc375401d8e662ce441e8129056d006e00d800b09860214262801d03723484abf932b12a624c40108d17004a09cc5018d152866137429d84b301e22932012c4c5045616740d48107099e2b2ca5b81591a290086262801d1a42130cabf801b0016002401080251a2a280402c871f099e24fa012c00b09861314690957f004212cc04284bf262a0d8c4974021898a39fc609827300a9007600e82212ab225544bf84c5097e12cc6858d0105ae)))) (q (q (ReplayFast.packedGroup 6 0xe0c37385e3253e4ccc68286d525560b3c46292e508ca0ae434d811d11960334202893e80230064651801f029a02bc0178ce9072e342c0048b37004a341c008852d035234143d2804700ea3432023c755107e1b9c07d8a4f195d00463aa8229008e20fc37385e301c20ae43d3801113dd011e10283bb03b500be65186ef03c61444b1a8a8f01ae01a2011c1212655007e00c8d071816005c011887b12aa00bc0ce801e805f0064a3685411a19008e00c8c0b00122cdc68384b11a02505c0608ca2803f342c7248fa30a4e569ca198d04802f002400c8127166e316c5c98079002e4a24019401780322e4c6058d0700122cdc62d887910ee21ec44692cd12aa51b49958d0d1a161d2c00b81750396149c02585951a0900660048023003e0cb400c802f036613046378b43174e307403c805510f623cc1d283d4802f1bbc1c680172a6900be2608023003230740048b43003e0d5c0ce8046803312c40048023009e0c945a1801f06ae06740a6832d1a4e25ec0398dd30a4e00bc29f8018805f0c940ce804d005d013e00f832d004600242608c6f16862e9c03c84b11a4e03744bd81cd033a03ac6a1401f8046007c3ac8835004e013c02884c1001231bc5a181e5174e068c03c889311e207c444681770a4e1bc2027c01f106a008c004804f09823074023c4b11a4e03740234055a512036a00fc01f0046002402a8b451686152c1064055803e008c004822300aa0144b228c6f1a822e9c075834f00f21bd46a181cd271a20bc0f8845a80ab007c011805700aa007c01188432db2152c6378ba7183a14f403c8171028234ba02bc0550aa6083200fc02300121d2c027801f00ab13046a0404f89822d0a00fc01f00a212c40274051829a0152027c74b004e20d43aa80230982349c0498c1c803f1d2c01387550982007a011c04f0046053402a8050809f013cb37852704ae008e027966f0a4e008c02b86f50555015e027966f134215fc01186ef00120b0c02b8071173a149c41f828101c21eac10a92710962096a038c83f0dde078c373836301c21e9c293814d1ba6023c4f788d10262077c0b0850680af20ec027966f00461eec2e180090eaa01c4a5040519076013cb3785271342008c3dd85c30012014402b875500e301fc258802e80af149c028857f107e1bbc19380570dde0b6c108828080af149c2bf8a8d042a53841c140518dea1aba027c02300120cb401380eb0dea1d2c9c686b90a4e54d464e40238046013c0a68051065a0156010931c80a3013c0a68023001220ec11385c307ba59bc02c88f50a4e255c6e9807300a201fc4bd84b101390146011804f029a59bc2938dd3001220ec03e89a10b0215fc02c85c31cb6015c1f4931709623492027c009107601f42e1804f004e2684b3785810a4e528425894331a4a2d04044897a809f0294004883b00fa26842c0804f174a31b45a08079096225ec692404facde149c004883b00fa26842c080230b8612c4027805100e2015456f405180120b0cb3785270e9620ec03e89a10b0215fc00188430046170c37784b1009e39c403880dd00aa224ca9088570f22014446e8b870d76094465092ad1ba21082011c009107601f49f585c3005a2ca401180870b4e2d6c1a7897b012d008e004883b00fa4fac2e1802700462684b378529103a149ca198c18810f170c016834300b3000c004883b00fa170c4d0857f00b24c5c0434059acde149c4d0881d0452508402c407d80fa2d1a02cc22710760f7447688df1342160440e8ce3079e532c67a81950309015e0a78009092a133441d8527004e015c4bd80731ba602d202bc9a10afe00245a383eb0b02015a02ac0f7058625ec4d083eb011201642d3404d804e59bc693802712f601cc06e966f02ca3074023c9c3196d00be111802707ba23b446f88f512ae23c44c9807d078e0b0c37795550b52027406e897b012a1e240398047017600bc114839503c604b415380550122149c1c6804d017e2b9457c966f15b634bc69b8cf7028a527439f93b7255609e442986ff0e4e1db432688a0813b34a469386871a450256013809381ba270c048c821193d01f6048800318ea12c42608d2b1a8603744498bad0126025403e966f134201cc293857f0cfe15aa04ac34318e9024e63a84b11a5603744498bad0982350c048800301be0d0c69a80dd11262eb411183c707ba26843c488f50afe248c98b8c23037a061c50a81470936339c2279349127a0522048c223004e35241ee88f512ae248c04984b1098234ac6a18091297a26842938a310afe053cab984dd13aa204c0e785748127009c2608d431342130404880270ad6024c0b28073096225ec69540938982350c0138d49146259ba048cd4905062eb2012c225043a00946838325172501a66868d0b098a2cdc0138d07044a20a496c80871a0602142e480691c8e331c3cf80bb072a3412042c57f02f224d203ac93500d34c349f64051a5ea59bc47a852700e2248ca6c844f2746124c6fa84f31ad1013e2938045098a0b0c03480591681011600482cc807f228c0224031800a02a405d81dd007611bca499008800b013c8f8803f000a46b400a920f1cd623fc425890510e623ec92e80bb046e020c018900f00a200ec1f0808523f60274a498e892a1e048c75086b3042e01d492888491306225c09a408580a211bc9044031807e) (q (ReplayFast.packedGroup 6 0xe497f8007001e0fe4118820f0d9600ec33240398e6600fa01bc037005a1bd401988430dde00e401e8043007e4bfa021c3f90a86083c0d5403da6da00d400186ef09261bd401e89bb0092210c12a804c80770a1c6f48671007500fe260832d016100f674b936d00661bd425880a1084a53d421a85432ae6267a01bc6ef0dea15fc01b80398e66146201bc4c100b900d637a88430dde11b42408035006e35a43c887e70e8a1d1c200804700aa2abc2f14037a81a00d601a86f5005a001600d8004806b00d402b8108806b1bd401983d3006e4db40c0806100be210c0bd846d14ba00e401a879080731ccc3ba8942806f1bd40198843135a1e5c97f83f918be4db4024806d2b6a0f0c029401d802e007201ac401048900be0018017136d00b60178037000e049401b8017098200d40164037898200bc689801107ed00be19680350982004462d802f18dd00d642184c10dde1ccc004838311a500ce35f85e2805f01641ac401b871a006a005cb8300150086092800b807e002a00fcd7906c5000e00184bd1d2e3bb400184bd002f4db40118020800712f40018017003e00441b04017897a007c011832d002e02d200fc003003d009e377800b15ee00fa00fc4bd0982009c62f84850226178c15c82b3003e149c3778489019e034c00e8c9f00962bdc01c8656803f005c00f84c1097a02c200fc4bd004d0076011801d084e055200ec0232639006e02b8a9c802b002c0318b0d00423a5c008825d0bde19042358419003a027c0b083c2801f1304377800f00020fc40b9849280271bbc3669429034a524c009400f8016011401084bd1d2e3bb2000c0010b7a002a000c0010016005400d906d0086003c8dd8207006a46cc01e801f222e016c2658200803f04c424b8447006a0c0c8df82fd131a469c940800d0785006e000800b003e46f4007889d003627cc8a1802f0bc5006e00d800b0002007c8de91b50cee003c44e9117050e273c079803103e6229c10b924d24ba178c74482a924be263a00dc0010016006c8a185e3003e46f4239906d001e2274017c67901360aa413e925912da00bc941401b80020054762801b234d0056000917705de00d2007c00f0916013a007d1bd14862c1c1508043015a042c8d380350042074c0078033145e0ad434482ef22ed0006000800a8027446c13291ca8017004c7fb8aad00d202340fe806500263fdc04680671f721a4c0378fe30136002c154803724ad002e7f18035011a01a438f800b00ce3ee40288e2f06ca0052028c08d00ce3ee40098ff7006f22ec438803709f63ff200ac0131fee188c0fe82fd05de00547f6822d00a213e49c6803280df004c7fb848515e100de01b803480d3019c7dc80131fee12042368ffd05223fe2033c013090a3fda032c9f31fa900de0e2803716c5004e009801f2001004e1f8869300ca14dc4f9869300ca004c5784065806a3fdc0338fb900ca020c181800a80cf3fdc4d5860f00260fec47f884b13e63f8c0178dbe8027004c0fe8cf880273f547fb8693006a50a417e82ef0a6e00540098fec80cb3fdc7dc80650d9a17ac7f184cb116e3982032c6931f722bc47fb8de313e63f8a02bc01f06e101563778ab480a3206c0fb40299086046a011c5ab0052077c00b8022805300a400c4023804608a41dd81a703b2109c32b802906b60eec37b86e70bc61ddc36282b904a5008e01181de809f019c0c44009801204e2026c2c30795012e004810c80930024047404785862a9201fc0091e9d00ee16188dc80730b0c2fd403380120b22018c0091659009654e81d70fd9001600a826f0009002e7ea82132bf6002c801401f8dde011200ac015200a007c2419010803f0054802846d2012011c7dd801f201a00cc00286050d2600240ee8039052257e404c8fcd007e1b4c159831c803f00542409004802b011c00a801f03b900561f880471f7600cca148bcd2bf200548088031201a00bc0128fe509265afc159900700660fc40238fbb002a40440128fe500760014304929111f623fc483884b0b22506c34f90130bb61eec58c87591a224b1412c804906260a7c4b34031808e3eec0199429179a0054808802f002a00c2023c009008e1e8c2429005006600143058041252223ec926809901160c0c1778ff52026012c7f74047890a401424480470132022c51994c106060bbc7fa90131fde1c4c138822906c5012e0198005091e56d4afc8fd7060e18bc2658248808f000c02240338dea0112017c0092689009633c8de92009007e03387f4802f16a437784bd002e1fbc1c684c103fe007c62f8527004a08f4574402583fe317c293838d1755008e0018018802f178c00b801f800612f400cc01106b5005e10986bf090a11cc2608003097a131400b811305720acc00c80cf01a603d403d86570039006600b8c5f0a4e044c00c87d30f5a05fc0374019907e0b0c3778654802f13140108064802313040088017015e009a00bc011065a006400486f10a4e316c59b8d07002e2e4c04080791a1a20b47a480328023007c00c800918b62cdc683802500222e4c03c80231a1603ac686882d159e340c2588d011e924a24293887b24e22b5c4aa9243010a1732008c01900122cdc0128ca31a0e007c37782c3029a014411480af033a342c0178ce9072e0044ad38d030b9e4b644a7871f151e237c41f85ad2c4e) (ReplayFast.packedGroup 4 0x506c2dd86710f760f0437e8308802b1304002800f0dea0044003801700ee01cc2938015027e00c462188331e9212c461f401580060f6c0f681c5035613dc181806a8023003c0898c5f09f2060c00780c70225003e00280188013004437a800506b6000c377801b189e236c61e8005189e20fc258835b00061bbc46d85e30d7e0024513802f089601dc0078015056601cc09582351799003e00186ef11b644845b7800f08de009200dc00506b6000c377801b027e008400f829b18790086002835b00061bbc5c888db1879007e002835b0982000c377802f153a313c46d8854803700141ad8009005e313c05a4009800a0d6c9b68b91004e238c7ea4005800a002400195868013001400b8009005a1bd4019884300061bbc051801f0042006c57a401f93e60ddc00f8fd48043001400b8021003700441ac4005806e00d429384c100061bbc2f182b3000a1ccc1e188a30055001600286f50bc6006c01b8033056600d4293802d0982000c377802900c62bd45d54005806a00cc3bd88d9005a00d442086f500090056007846f002900de01a802d0dea004401b8a1f1fa900de0878035806e00d401c8c5e806f1bd43cb832d0dde052c05a4035806a1bd44218049006e1e44b598745032100de37a8033006e11bc0398035005a210c00186ef0d9a))) (q (ReplayFast.packedGroup 2 0xf0c0068011047d00363d6800d1525004608a8008800f16ac00e40018012005c000883f07850006004800f0092000c28e80171ad6001c58680730156002437786cd024a0f0c00087bb0b760a52007c00f0012001426086ef0d9a1bd400880731d2e005c0038015187a06944de8821289a325400080410026) (q (ReplayFast.packedGroup 1 0x3c4f9800500020d8c9b680030dde2b54569800a80030004011800506b6003c18d80090bc61afc46c40018bc600240008007001e1bbc35f89f30772) (ReplayFast.packedGroup 0 0x45097a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35599 : (runProg 6 (evenMask 217) (s35599,get4 s35599 0) p35599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h74 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3242 63),Z6827,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4108,Z7723,(R u79 Z746 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5128 u36 36),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2540 113),Z6092,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3412,Z6984,(R Z165 u36 36)⟩,⟨(R Z1049 u17 17),Z4364,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5302 u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2731 113),Z6298,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3637,(R Z7169 u74 74),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1307 26),Z4694,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z5709 u36 36) u96 96),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u49 Z2926 49),Z6512,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z608,Z3830,Z7576,Z608⟩,⟨Z1493,(R Z4949 u86 86),Z1493,Z1493⟩,⟨Z2351,Z5955,Z2351,Z2351⟩,⟨Z3110,Z6664,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3260 127),Z6876,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4160,Z7787,(R u15 Z765 15)⟩,⟨Z1813,(R Z5155 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2573 113),(R Z6122 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3464,Z7035,(R u1 Z207 1)⟩,⟨(R u18 Z1094 18),Z4492,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 Z2004 104),(R Z5362 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2778 u38 38),Z6402,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z423 1),Z3684,Z7340,(R u1 Z423 1)⟩,⟨Z1383,Z4746,Z1383,Z1383⟩,⟨Z2238,(R Z5750 u96 96),Z2238,Z2238⟩,⟨(R u26 Z2969 26),Z6548,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z634 15),Z3874,Z7630,(R u15 Z634 15)⟩,⟨Z1510,(R Z5013 u36 36),Z1510,Z1510⟩,⟨(R u106 Z2386 106),Z5991,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3128 63),Z6699,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u127 Z3293 127),Z6917,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z4214 u36 36) u84 84),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1859,(R (R Z5203 u84 84) u86 86),Z1859,Z1859⟩,⟨(R u113 Z2635 113),(R Z6151 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z261,Z3531,(R Z7102 u74 74),Z261⟩,⟨(R u88 Z1218 88),(R Z4540 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5392 u86 86),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2846 127),Z6438,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3735,Z7423,(R u15 Z519 15)⟩,⟨Z1404,(R Z4863 u36 36),Z1404,Z1404⟩,⟨Z2275,(R Z5784 u36 36),Z2275,Z2275⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z684,Z4000,Z7652,Z684⟩,⟨(R (R Z1551 u86 86) u90 90),Z5049,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6023,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,Z6728,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,Z6945,(R u65 Z116 65)⟩,⟨(R u18 Z972 18),(R Z4290 u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u102 Z1900 102),(R (R Z5264 u84 84) u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2687,Z6252,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z318 15),Z3591,(R Z7120 u74 74),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),(R Z4582 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2113 106),(R Z5611 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u88 Z2889 88),Z6474,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z569,Z3773,Z7453,Z569⟩,⟨(R (R Z1445 u84 84) u96 96),Z4917,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2303,Z5863,Z2303,Z2303⟩,⟨Z3086,Z6608,Z3086,Z3086⟩⟩,⟨⟨(R Z723 u74 74),Z4052,Z7683,(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6059,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,Z6778,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3248 127),Z6831,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4119,Z7727,(R u79 Z750 79)⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨(R u49 Z2544 49),Z6098,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z185,Z3420,Z6990,Z185⟩,⟨(R Z1070 u86 86),Z4448,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5308 u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z390,Z3644,Z7295,Z390⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨Z2189,(R (R Z5714 u36 36) u96 96),Z2189,Z2189⟩,⟨(R u49 Z2932 49),Z6521,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z612 u74 74),Z3847,Z7585,(R Z612 u74 74)⟩,⟨Z1497,(R Z4980 u96 96),Z1497,Z1497⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5960 u74 74),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3114,Z6675,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3265 63),Z6882,(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4174,Z7814,(R u79 Z785 79)⟩,⟨(R u104 Z1845 104),Z5178,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2595 49),(R Z6126 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R Z7065 u74 74),(R u65 Z221 65)⟩,⟨Z1129,Z4502,Z1129,Z1129⟩,⟨Z2016,(R (R Z5369 u86 86) u96 96),Z2016,Z2016⟩,⟨Z2790,Z6410,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3701,Z7349,(R u65 Z447 65)⟩,⟨Z1392,(R Z4758 u36 36),Z1392,Z1392⟩,⟨Z2248,(R Z5766 u36 36),Z2248,Z2248⟩,⟨(R Z2986 u42 42),Z6555,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z648 79),Z3878,Z7638,(R u79 Z648 79)⟩,⟨Z1514,(R Z5018 u36 36),Z1514,Z1514⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5998,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3152 127),Z6706,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z6928,Z88⟩,⟨(R Z939 u17 17),(R Z4238 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u104 Z1863 104),(R (R Z5207 u84 84) u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2652,(R Z6158 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R Z271 u38 38),Z3540,(R Z7107 u74 74),(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4546 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2074 104),(R Z5406 u86 86),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2852 127),Z6445,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3745,Z7428,(R u79 Z539 79)⟩,⟨(R u26 Z1408 26),Z4879,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u106 Z2279 106),(R Z5788 u36 36),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u127 Z3050 127),Z6584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z691,(R Z4010 u36 36),Z7663,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5053,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u40 40),Z6028,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3201,(R Z6736 u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,Z6970,(R u65 Z127 65)⟩,⟨Z980,(R Z4300 u86 86),Z980,Z980⟩,⟨Z1911,(R (R Z5269 u36 36) u84 84),Z1911,Z1911⟩,⟨(R Z2696 u84 84),Z6263,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3596,(R Z7125 u74 74),(R u79 Z334 79)⟩,⟨(R u26 Z1291 26),Z4632,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2163 106),(R (R Z5653 u36 36) u96 96),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 Z2897 104),Z6480,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z580,Z3799,Z7466,Z580⟩,⟨Z1469,(R (R Z4926 u84 84) u96 96),Z1469,Z1469⟩,⟨Z2317,Z5874,Z2317,Z2317⟩,⟨Z3093,Z6616,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z730 15),(R Z4060 u86 86),Z7687,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5077 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z6064,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,Z6790,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3252 127),Z6837,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z4127 u86 86),Z7731,(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5144 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6107 u74 74),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3452,Z7008,(R Z191 u84 84)⟩,⟨Z1075,Z4456,Z1075,Z1075⟩,⟨(R u102 Z1969 102),(R Z5312 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2750,Z6316,Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3651,Z7321,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,Z4720,Z1366,Z1366⟩,⟨Z2198,(R Z5738 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2946 113),Z6532,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z616,Z3859,Z7596,Z616⟩,⟨Z1502,Z4989,Z1502,Z1502⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨Z3118,Z6683,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3269 63),(R Z6890 u74 74),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4184,Z7843,(R u79 Z791 79)⟩,⟨(R u104 Z1850 104),Z5183,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2610 49),(R Z6131 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R Z7071 u74 74),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z4515 u36 36) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5374 u36 36) u86 86),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R Z455 u74 74),Z3719,Z7372,(R Z455 u74 74)⟩,⟨(R u26 Z1396 26),(R Z4780 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5776 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3002,Z6562,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),Z3884,Z7642,(R u79 Z659 79)⟩,⟨(R u26 Z1518 26),Z5031,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z6712,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,Z6935,(R u1 Z92 1)⟩,⟨Z961,(R Z4246 u84 84),Z961,Z961⟩,⟨Z1886,(R (R Z5247 u84 84) u96 96),Z1886,Z1886⟩,⟨(R Z2668 u36 36),(R Z6163 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z288 102),Z3566,(R Z7112 u74 74),(R u102 Z288 102)⟩,⟨(R u26 Z1236 26),(R Z4558 u36 36),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2095,(R Z5413 u86 86),Z2095,Z2095⟩,⟨Z2870,Z6452,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z3759,Z7433,(R u79 Z550 79)⟩,⟨Z1412,Z4897,Z1412,Z1412⟩,⟨(R u106 Z2283 106),Z5832,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u127 Z3061 127),Z6591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,Z4032,Z7674,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5061 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2491 104),Z6040,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3209,(R Z6747 u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z6974,Z139⟩,⟨Z990,(R Z4310 u86 86),Z990,Z990⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5274 u36 36) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2700,Z6276,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3616,(R Z7144 u74 74),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z4640,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u106 Z2168 106),(R Z5660 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 Z2902 104),Z6488,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z586,Z3814,Z7484,Z586⟩,⟨Z1479,(R Z4933 u84 84),Z1479,Z1479⟩,⟨Z2339,Z5906,Z2339,Z2339⟩,⟨Z3099,Z6624,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z735 15),(R Z4080 u96 96),Z7694,(R u15 Z735 15)⟩,⟨Z1712,(R Z5083 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3229,Z6816,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3256 127),Z6861,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4146 u96 96),Z7767,(R u15 Z761 15)⟩,⟨Z1799,(R Z5151 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2568 113),(R Z6118 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3458,Z7031,(R u1 Z199 1)⟩,⟨Z1084,Z4468,Z1084,Z1084⟩,⟨Z1990,(R (R Z5353 u36 36) u86 86),Z1990,Z1990⟩,⟨Z2768,Z6340,Z2768,Z2768⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3666,Z7334,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1375,Z4732,Z1375,Z1375⟩,⟨Z2214,(R Z5746 u96 96),Z2214,Z2214⟩,⟨(R u113 Z2955 113),Z6538,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3864,Z7625,(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),(R Z5008 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2382 102),Z5984,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3122,Z6691,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u63 Z3273 63),(R Z6897 u74 74),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4202 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R (R Z5196 u84 84) u86 86),Z1854,Z1854⟩,⟨(R u113 Z2624 113),(R Z6139 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z3521,(R Z7095 u74 74),Z244⟩,⟨(R u88 Z1161 88),(R Z4530 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2066 104),(R (R Z5379 u36 36) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),Z6432,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u26 Z476 26),Z3726,Z7395,(R u26 Z476 26)⟩,⟨Z1400,(R Z4853 u96 96),Z1400,Z1400⟩,⟨(R u106 Z2269 106),(R Z5780 u36 36),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3013 u90 90),Z6567,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z676,Z3978,Z7647,Z676⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5043,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6016,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z6719,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,Z6941,(R u1 Z103 1)⟩,⟨(R Z965 u84 84),(R (R Z4270 u86 86) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5257 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2673 u36 36),Z6236,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3577,(R Z7116 u74 74),(R u15 Z305 15)⟩,⟨Z1273,(R Z4574 u36 36),Z1273,Z1273⟩,⟨(R Z2107 u42 42),(R Z5603 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6463,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),Z3763,Z7441,(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z4910 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2293,Z5855,Z2293,Z2293⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨(R Z719 u74 74),Z4040,Z7679,(R Z719 u74 74)⟩,⟨Z1629,(R Z5067 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6050,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,Z6774,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z158,Z3394,Z6979,Z158⟩,⟨Z1032,Z4340,Z1032,Z1032⟩,⟨(R u102 Z1957 102),(R Z5290 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2707 49),Z6288,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z3620,(R Z7165 u74 74),Z354⟩,⟨(R u26 (R u18 Z1303 18) 26),Z4680,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u106 Z2176 106),(R Z5670 u36 36),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2912,Z6495,Z2912,Z2912⟩⟩,⟨⟨Z591,Z3826,Z7569,Z591⟩,⟨Z1483,(R (R Z4942 u36 36) u86 86),Z1483,Z1483⟩,⟨Z2344,Z5934,Z2344,Z2344⟩,⟨Z3106,Z6656,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z742 79),Z4098,Z7706,(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5087 u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2535 113),Z6084,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),Z6821,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3244 63),Z6828,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4110,Z7724,(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5130,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2541,Z6094,Z2541,Z2541⟩⟩,⟨⟨(R Z167 u36 36),Z3415,Z6986,(R Z167 u36 36)⟩,⟨Z1063,(R Z4426 u96 96),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5303 u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2732 113),Z6300,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3639,(R Z7170 u74 74),(R u88 Z382 88)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z4696,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5711 u36 36) u96 96),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u49 Z2927 49),Z6516,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z609,Z3831,Z7577,Z609⟩,⟨Z1494,(R Z4950 u86 86),Z1494,Z1494⟩,⟨Z2352,Z5956,Z2352,Z2352⟩,⟨Z3111,Z6667,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3261 127),Z6878,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4168,Z7792,(R u15 Z766 15)⟩,⟨Z1814,(R Z5156 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2575 113),(R Z6123 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3465,Z7036,(R u1 Z211 1)⟩,⟨(R u18 Z1095 18),Z4494,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 Z2006 104),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2779 u38 38),Z6404,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3686,Z7341,(R u1 Z424 1)⟩,⟨Z1388,Z4747,Z1388,Z1388⟩,⟨Z2240,(R Z5762 u36 36),Z2240,Z2240⟩,⟨(R u26 Z2972 26),Z6551,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z645 79),Z3875,Z7631,(R u79 Z645 79)⟩,⟨(R u26 Z1511 26),(R Z5015 u36 36),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u106 Z2387 106),Z5992,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3136 63),Z6700,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3295 127),Z6920,(R u65 Z62 65)⟩,⟨Z917,(R (R Z4216 u36 36) u84 84),Z917,Z917⟩,⟨Z1860,(R (R Z5204 u84 84) u86 86),Z1860,Z1860⟩,⟨(R u113 Z2636 113),(R Z6152 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z268,Z3536,(R Z7104 u74 74),Z268⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4542 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5393 u86 86),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2847 127),Z6440,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3739,Z7424,(R u15 Z524 15)⟩,⟨(R u26 Z1405 26),(R Z4864 u36 36),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2276,(R Z5785 u36 36),Z2276,Z2276⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z688,Z4002,Z7657,Z688⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5050,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2454,Z6024,Z2454,Z2454⟩,⟨Z3197,Z6729,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3355,Z6959,(R u65 Z117 65)⟩,⟨(R u18 Z973 18),(R Z4294 u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u102 Z1905 102),(R (R Z5265 u84 84) u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2690,Z6255,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z320 15),Z3593,(R Z7122 u74 74),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z4584 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2115 106),(R Z5612 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 Z2891 104),Z6475,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z576,Z3774,Z7459,Z576⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z4920,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨Z3087,Z6611,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z726 15),(R Z4054 u84 84),Z7684,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6060,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3221,Z6781,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3249 127),Z6834,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4120,Z7728,(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5138 u36 36) u96 96),Z1783,Z1783⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6099,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3432,Z6999,(R Z188 u84 84)⟩,⟨(R Z1071 u86 86),Z4450,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5309 u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2743 113),Z6311,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3645,Z7296,(R u88 Z391 88)⟩,⟨Z1355,Z4710,Z1355,Z1355⟩,⟨Z2191,(R (R Z5715 u36 36) u96 96),Z2191,Z2191⟩,⟨Z2935,Z6522,Z2935,Z2935⟩⟩,⟨⟨(R Z613 u74 74),Z3848,Z7586,(R Z613 u74 74)⟩,⟨Z1499,(R Z4981 u36 36),Z1499,Z1499⟩,⟨(R (R Z2370 u38 38) u42 42),Z5968,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3115,Z6676,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3266 63),Z6883,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4176,Z7815,(R u79 Z786 79)⟩,⟨Z1847,Z5179,Z1847,Z1847⟩,⟨(R u49 Z2596 49),(R Z6127 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3491,(R Z7067 u74 74),(R u65 Z225 65)⟩,⟨Z1141,Z4506,Z1141,Z1141⟩,⟨Z2029,(R (R Z5370 u86 86) u96 96),Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6411,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3703,Z7350,(R u65 Z449 65)⟩,⟨Z1393,Z4762,Z1393,Z1393⟩,⟨Z2249,(R Z5767 u36 36),Z2249,Z2249⟩,⟨Z2992,Z6556,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z656 79),Z3879,Z7639,(R u79 Z656 79)⟩,⟨Z1515,(R Z5019 u36 36),Z1515,Z1515⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5999,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3153 127),Z6707,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,Z6929,(R u1 Z89 1)⟩,⟨(R Z940 u17 17),(R Z4240 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1864,(R (R Z5236 u84 84) u96 96),Z1864,Z1864⟩,⟨Z2654,(R Z6159 u74 74),Z2654,Z2654⟩⟩,⟨⟨(R Z272 u38 38),Z3542,(R Z7108 u74 74),(R Z272 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4548 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 Z2076 104),(R Z5408 u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,Z6446,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z543 79),Z3746,Z7429,(R u79 Z543 79)⟩,⟨(R u26 Z1409 26),Z4890,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u106 Z2280 106),Z5823,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3051 127),Z6586,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,(R Z4012 u36 36),Z7664,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R Z6030 u74 74),Z2477,Z2477⟩,⟨Z3202,(R Z6737 u74 74),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z6971,(R u65 Z128 65)⟩,⟨(R u18 Z984 18),(R Z4302 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1923,(R (R Z5271 u36 36) u84 84),Z1923,Z1923⟩,⟨(R Z2697 u84 84),Z6264,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3613,(R Z7126 u74 74),(R u79 Z335 79)⟩,⟨(R u26 Z1292 26),Z4634,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2164 106),(R Z5655 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2898 88),Z6483,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z581,Z3800,Z7467,Z581⟩,⟨Z1470,(R (R Z4927 u36 36) u84 84),Z1470,Z1470⟩,⟨Z2318,(R Z5882 u74 74),Z2318,Z2318⟩,⟨Z3094,Z6619,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z731 15),Z4064,Z7688,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5078 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6066,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3226,Z6791,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3253 127),Z6838,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4138,Z7740,(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5145 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6108 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3454,Z7026,(R Z192 u84 84)⟩,⟨(R u18 Z1081 18),Z4460,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1975 102),(R (R Z5341 u86 86) u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2753,Z6332,Z2753,Z2753⟩⟩,⟨⟨(R u88 Z396 88),Z3661,Z7331,(R u88 Z396 88)⟩,⟨Z1369,Z4724,Z1369,Z1369⟩,⟨Z2203,(R Z5739 u96 96),Z2203,Z2203⟩,⟨(R u113 Z2947 113),Z6534,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3860,Z7604,(R Z617 u74 74)⟩,⟨Z1503,(R (R Z5002 u36 36) u96 96),Z1503,Z1503⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5980,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3119,Z6684,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u63 Z3270 63),(R Z6891 u74 74),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z793 79),Z4186,Z7846,(R u79 Z793 79)⟩,⟨(R u104 Z1851 104),Z5187,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2621 113),(R Z6132 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R Z7074 u74 74),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R (R Z4516 u36 36) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5376 u36 36) u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u26 Z462 26),Z3722,Z7389,(R u26 Z462 26)⟩,⟨(R u26 Z1397 26),(R Z4782 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5777 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u106 Z3003 106),Z6563,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z660 79),Z3885,Z7643,(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),Z5032,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6011,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6713 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3325,Z6936,(R u1 Z100 1)⟩,⟨Z962,(R Z4250 u84 84),Z962,Z962⟩,⟨Z1887,(R (R Z5248 u36 36) u84 84),Z1887,Z1887⟩,⟨(R Z2670 u36 36),(R Z6164 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3572,(R Z7113 u74 74),(R u102 Z291 102)⟩,⟨(R u26 Z1239 26),(R Z4560 u36 36),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2096,(R Z5414 u86 86),Z2096,Z2096⟩,⟨(R Z2880 u40 40),Z6455,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3760,Z7434,(R u79 Z551 79)⟩,⟨Z1413,Z4898,Z1413,Z1413⟩,⟨(R u106 Z2284 106),Z5833,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u127 Z3062 127),Z6592,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z711,Z4034,Z7676,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5062 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,Z6042,Z2503,Z2503⟩,⟨Z3210,Z6764,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z6976,Z141⟩,⟨Z1023,(R Z4312 u86 86),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5275 u36 36) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2701 49),Z6280,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3617,(R Z7148 u74 74),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),Z4644,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2170 106),(R Z5662 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2903 88),Z6491,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z588,Z3816,Z7486,Z588⟩,⟨Z1480,(R Z4935 u84 84),Z1480,Z1480⟩,⟨Z2341,Z5915,Z2341,Z2341⟩,⟨Z3100,Z6627,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z737 15),(R Z4082 u36 36),Z7695,(R u15 Z737 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5084 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3232 63),Z6817,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3257 127),Z6869,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4148 u96 96),Z7771,(R u15 Z762 15)⟩,⟨Z1808,(R Z5152 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2569 113),(R Z6119 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,Z7032,(R u1 Z200 1)⟩,⟨Z1085,(R Z4470 u96 96),Z1085,Z1085⟩,⟨(R Z1999 u40 40),(R Z5355 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2774 u38 38),Z6342,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z406,Z3668,Z7335,Z406⟩,⟨Z1376,Z4733,Z1376,Z1376⟩,⟨Z2217,(R Z5747 u96 96),Z2217,Z2217⟩,⟨(R u113 Z2956 113),Z6539,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3866,Z7626,(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),(R Z5009 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2383 102),Z5986,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3123,Z6692,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3274 63),(R Z6898 u74 74),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4206 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1855 104),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2632 113),(R Z6140 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3524,(R Z7096 u74 74),Z247⟩,⟨(R u88 Z1162 88),(R Z4534 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5380 u36 36) u86 86),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3729,Z7396,(R Z481 u42 42)⟩,⟨Z1401,(R Z4854 u96 96),Z1401,Z1401⟩,⟨(R u106 Z2270 106),(R Z5781 u36 36),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3018,Z6568,Z3018,Z3018⟩⟩,⟨⟨Z678,Z3980,Z7649,Z678⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5044,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z6720,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3345,Z6942,(R u1 Z104 1)⟩,⟨(R Z966 u84 84),(R (R Z4274 u36 36) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2678,Z6242,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z308 15),Z3578,(R Z7117 u74 74),(R u15 Z308 15)⟩,⟨Z1274,(R Z4575 u36 36),Z1274,Z1274⟩,⟨(R Z2108 u42 42),(R Z5604 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6464,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z562,Z3764,Z7442,Z562⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z4911 u36 36),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨Z3079,Z6599,Z3079,Z3079⟩⟩,⟨⟨(R Z720 u74 74),Z4044,Z7680,(R Z720 u74 74)⟩,⟨(R Z1630 u24 24),(R Z5069 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z6051,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3215,Z6775,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z162,Z3395,Z6980,Z162⟩,⟨(R Z1045 u17 17),Z4348,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u102 Z1958 102),(R Z5298 u84 84),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2717 49),Z6290,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z364,Z3632,(R Z7166 u74 74),Z364⟩,⟨(R u26 Z1304 26),Z4684,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 Z2179 106),(R Z5671 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2914 49),Z6496,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z599,Z3827,Z7572,Z599⟩,⟨Z1490,(R Z4946 u86 86),Z1490,Z1490⟩,⟨Z2345,Z5938,Z2345,Z2345⟩,⟨Z3107,Z6659,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z743 79),Z4100,Z7709,(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5116 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2536 113),Z6087,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),Z6824,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3245 63),Z6829,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4112,Z7725,(R u79 Z748 79)⟩,⟨(R u106 Z1758 106),Z5134,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2542 49),Z6095,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z172,Z3417,Z6987,Z172⟩,⟨Z1064,(R Z4428 u96 96),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5305 u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2733 113),Z6304,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3641,(R Z7171 u74 74),(R u88 Z385 88)⟩,⟨(R u26 Z1311 26),Z4700,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5712 u36 36) u96 96),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u49 Z2929 49),Z6519,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z610,Z3832,Z7583,Z610⟩,⟨Z1495,(R Z4951 u86 86),Z1495,Z1495⟩,⟨Z2358,(R Z5958 u74 74),Z2358,Z2358⟩,⟨Z3112,Z6668,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3262 127),Z6879,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4170,Z7807,(R u15 Z767 15)⟩,⟨Z1815,Z5166,Z1815,Z1815⟩,⟨(R Z2593 u82 82),(R Z6124 u74 74),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z212 1),Z3467,(R Z7056 u74 74),(R u1 Z212 1)⟩,⟨Z1096,Z4498,Z1096,Z1096⟩,⟨(R u104 Z2010 104),(R (R Z5365 u86 86) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2781,Z6406,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z426 1),Z3697,Z7342,(R u1 Z426 1)⟩,⟨Z1389,(R Z4752 u86 86),Z1389,Z1389⟩,⟨Z2241,(R Z5763 u36 36),Z2241,Z2241⟩,⟨(R u26 Z2978 26),Z6552,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z646 79),Z3876,Z7632,(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z5016 u36 36),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u102 Z2389 102),Z5995,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3140 63),Z6703,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3296 127),Z6921,(R u65 Z65 65)⟩,⟨Z922,(R Z4222 u84 84),Z922,Z922⟩,⟨(R u104 Z1861 104),(R (R Z5205 u84 84) u86 86),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2645,(R Z6155 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R Z269 u38 38),Z3538,(R Z7105 u74 74),(R Z269 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4543 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5404 u86 86),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2849 127),Z6442,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3741,Z7425,(R u15 Z525 15)⟩,⟨(R u26 Z1406 26),(R Z4866 u36 36),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2277,(R Z5786 u36 36),Z2277,Z2277⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,(R Z4006 u96 96),Z7661,Z689⟩,⟨Z1553,Z5051,Z1553,Z1553⟩,⟨Z2466,Z6026,Z2466,Z2466⟩,⟨Z3199,Z6730,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z6960,(R u65 Z118 65)⟩,⟨(R u18 Z974 18),(R Z4298 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z1906 102),(R (R Z5266 u84 84) u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2694,Z6256,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z328 79),Z3594,(R Z7123 u74 74),(R u79 Z328 79)⟩,⟨Z1287,(R Z4588 u36 36),Z1287,Z1287⟩,⟨(R u106 Z2116 106),(R Z5615 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u88 Z2892 88),Z6476,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z578,Z3793,Z7460,Z578⟩,⟨Z1447,(R (R Z4921 u84 84) u86 86),Z1447,Z1447⟩,⟨Z2313,Z5865,Z2313,Z2313⟩,⟨Z3088,Z6612,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z727 15),(R Z4056 u84 84),Z7685,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,Z6782,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3250 127),Z6835,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),(R Z4122 u84 84),Z7729,(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5140 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2546 49),Z6100,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z189,Z3434,Z7004,Z189⟩,⟨(R Z1072 u86 86),Z4452,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1967 102),(R Z5310 u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2744 113),Z6312,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3647,Z7299,(R u104 Z392 104)⟩,⟨Z1363,Z4712,Z1363,Z1363⟩,⟨Z2193,(R (R Z5716 u36 36) u96 96),Z2193,Z2193⟩,⟨(R u113 Z2940 113),Z6524,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3854,Z7587,(R Z614 u74 74)⟩,⟨Z1500,Z4987,Z1500,Z1500⟩,⟨(R (R Z2374 u38 38) u42 42),Z5970,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3116,Z6679,Z3116,Z3116⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3267 63),(R Z6886 u74 74),Z35⟩,⟨(R u79 Z788 79),Z4178,Z7834,(R u79 Z788 79)⟩,⟨Z1848,Z5180,Z1848,Z1848⟩,⟨(R u49 Z2597 49),(R Z6128 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,(R Z7069 u74 74),(R u65 Z226 65)⟩,⟨Z1142,Z4510,Z1142,Z1142⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5371 u86 86) u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u102 Z2796 102),Z6412,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3706,Z7351,(R u65 Z450 65)⟩,⟨Z1394,(R (R Z4768 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2252,(R Z5774 u36 36),Z2252,Z2252⟩,⟨(R u106 Z2994 106),Z6559,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z657 79),Z3880,Z7640,(R u79 Z657 79)⟩,⟨Z1516,(R Z5020 u36 36),Z1516,Z1516⟩,⟨(R u106 Z2393 106),Z6000,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3154 127),Z6708,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3320,Z6931,(R u1 Z90 1)⟩,⟨(R Z941 u17 17),(R Z4242 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1868,(R (R Z5237 u36 36) u84 84),Z1868,Z1868⟩,⟨Z2656,(R Z6160 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R Z273 u38 38),Z3543,(R Z7109 u74 74),(R Z273 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4550 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2081 104),(R Z5411 u86 86),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2859,Z6447,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z544 79),Z3756,Z7430,(R u79 Z544 79)⟩,⟨(R u26 Z1410 26),Z4894,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2281 106),Z5824,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u127 Z3056 127),Z6587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4020,Z7665,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),(R Z6031 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3203,(R Z6744 u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z6972,(R u65 Z129 65)⟩,⟨(R u18 Z985 18),(R Z4306 u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5272 u36 36) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2698 u84 84),Z6272,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3614,(R Z7127 u74 74),(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z4636,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u106 Z2165 106),(R Z5657 u96 96),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u88 Z2900 88),Z6484,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z583,Z3810,Z7478,Z583⟩,⟨Z1471,(R Z4931 u84 84),Z1471,Z1471⟩,⟨Z2319,Z5890,Z2319,Z2319⟩,⟨Z3096,Z6620,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z732 15),Z4072,Z7691,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3227,Z6806,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3254 127),Z6854,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4140,Z7758,(R u15 Z759 15)⟩,⟨Z1791,(R Z5147 u96 96),Z1791,Z1791⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6110 u74 74),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3455,Z7028,(R Z193 u84 84)⟩,⟨(R u18 Z1082 18),Z4464,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1977,(R Z5350 u86 86),Z1977,Z1977⟩,⟨Z2757,Z6335,Z2757,Z2757⟩⟩,⟨⟨(R u104 Z397 104),Z3663,Z7332,(R u104 Z397 104)⟩,⟨Z1370,Z4726,Z1370,Z1370⟩,⟨Z2204,(R Z5740 u96 96),Z2204,Z2204⟩,⟨(R u113 Z2952 113),Z6535,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,Z3861,Z7611,Z618⟩,⟨Z1504,(R Z5006 u96 96),Z1504,Z1504⟩,⟨(R u106 Z2380 106),Z5982,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3120,Z6687,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3271 63),(R Z6892 u74 74),(R u1 Z39 1)⟩,⟨(R Z810 u96 96),Z4188,Z7848,(R Z810 u96 96)⟩,⟨Z1852,Z5189,Z1852,Z1852⟩,⟨(R u113 Z2622 113),(R Z6135 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3506,(R Z7080 u74 74),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z4522 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2061 104),(R (R Z5377 u36 36) u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2815 63),Z6428,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u26 Z465 26),Z3724,Z7392,(R u26 Z465 26)⟩,⟨(R u26 Z1398 26),(R (R Z4789 u36 36) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5778 u36 36),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u106 Z3005 106),Z6564,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z669,Z3886,Z7644,Z669⟩,⟨Z1520,Z5034,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6012,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6715,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,Z6937,(R u1 Z101 1)⟩,⟨Z963,(R Z4262 u86 86),Z963,Z963⟩,⟨(R Z1892 u38 38),(R Z5254 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2671 u36 36),(R Z6166 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3574,(R Z7114 u74 74),(R Z294 u86 86)⟩,⟨(R u26 Z1241 26),(R Z4568 u36 36),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2104 u42 42),Z5495,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2881 u24 24),Z6456,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3761,Z7439,(R u79 Z555 79)⟩,⟨Z1414,(R Z4904 u84 84),Z1414,Z1414⟩,⟨Z2287,Z5853,Z2287,Z2287⟩,⟨(R u127 Z3063 127),Z6594,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z712,Z4036,Z7677,Z712⟩,⟨(R Z1627 u24 24),(R (R Z5063 u36 36) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,Z6767,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z147,Z3392,Z6977,Z147⟩,⟨Z1025,(R Z4330 u36 36),Z1025,Z1025⟩,⟨(R u102 Z1955 102),(R (R Z5276 u36 36) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2705 49),Z6283,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z349,Z3618,(R Z7151 u74 74),Z349⟩,⟨(R u26 (R u18 Z1299 18) 26),Z4648,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u106 Z2173 106),(R Z5667 u36 36),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6492,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z589,Z3817,Z7567,Z589⟩,⟨Z1481,(R Z4936 u84 84),Z1481,Z1481⟩,⟨Z2342,Z5918,Z2342,Z2342⟩,⟨Z3101,Z6628,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z739 15),(R Z4084 u36 36),Z7697,(R u15 Z739 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5085 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2533 113),Z6080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),Z6818,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3258 127),Z6874,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4152 u36 36),Z7775,(R u15 Z763 15)⟩,⟨Z1811,(R Z5153 u36 36),Z1811,Z1811⟩,⟨(R u113 Z2570 113),(R Z6120 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3462,Z7033,(R u1 Z201 1)⟩,⟨Z1086,(R Z4472 u96 96),Z1086,Z1086⟩,⟨(R Z2001 u40 40),(R Z5359 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2776 u38 38),Z6344,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3670,Z7338,(R u1 Z414 1)⟩,⟨Z1381,(R Z4740 u96 96),Z1381,Z1381⟩,⟨Z2236,(R Z5748 u96 96),Z2236,Z2236⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3868,Z7627,(R u15 Z630 15)⟩,⟨Z1508,(R Z5010 u96 96),Z1508,Z1508⟩,⟨Z2384,Z5988,Z2384,Z2384⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u127 Z3291 127),(R Z6899 u74 74),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 (R u18 Z875 18) 26),(R (R Z4210 u84 84) u96 96),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u104 Z1856 104),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2633 113),(R Z6147 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z249,Z3525,(R Z7098 u74 74),Z249⟩,⟨(R u88 Z1165 88),(R Z4536 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5381 u36 36) u86 86),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2840 127),Z6435,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z512,Z3730,Z7415,Z512⟩,⟨Z1402,(R Z4855 u96 96),Z1402,Z1402⟩,⟨(R u106 Z2271 106),(R Z5782 u36 36),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3019 63),Z6570,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z680,(R Z3982 u84 84),Z7650,Z680⟩,⟨(R (R Z1549 u90 90) u96 96),Z5046,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6020,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,Z6726,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z113,Z3351,Z6943,Z113⟩,⟨(R Z967 u84 84),(R (R Z4276 u36 36) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R (R Z5260 u84 84) u96 96),Z1897,Z1897⟩,⟨Z2681,Z6244,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z309 15),Z3579,(R Z7118 u74 74),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z4576 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2110 106),(R Z5605 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6471,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z565,Z3765,Z7445,Z565⟩,⟨(R (R Z1443 u90 90) u96 96),Z4913,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2300,Z5857,Z2300,Z2300⟩,⟨Z3082,Z6600,Z3082,Z3082⟩⟩,⟨⟨Z721,Z4046,Z7681,Z721⟩,⟨(R Z1631 u24 24),(R Z5070 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,Z6776,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3397,Z6981,(R Z163 u36 36)⟩,⟨(R Z1046 u17 17),Z4356,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u102 Z1959 102),(R Z5299 u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2719 49),Z6291,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3633,(R Z7167 u74 74),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z4688,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u106 Z2183 106),Z5683,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2920 49),Z6498,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z600,Z3828,Z7573,Z600⟩,⟨Z1491,(R Z4947 u86 86),Z1491,Z1491⟩,⟨Z2347,Z5942,Z2347,Z2347⟩,⟨Z3108,Z6660,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z744 79),Z4104,Z7720,(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5117 u36 36),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3247 63),Z6830,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4116,Z7726,(R u79 Z749 79)⟩,⟨Z1765,Z5135,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6096,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z178,Z3418,Z6989,Z178⟩,⟨Z1065,(R Z4432 u36 36),Z1065,Z1065⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5307 u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2738 113),Z6308,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3642,(R Z7172 u74 74),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z4704,Z1341,Z1341⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z5713 u36 36) u96 96),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u49 Z2930 49),Z6520,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z611,Z3841,Z7584,Z611⟩,⟨Z1496,(R Z4956 u36 36),Z1496,Z1496⟩,⟨Z2364,(R Z5959 u74 74),Z2364,Z2364⟩,⟨Z3113,Z6672,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3263 127),Z6881,(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4172,Z7809,(R u15 Z768 15)⟩,⟨Z1817,Z5168,Z1817,Z1817⟩,⟨Z2594,(R Z6125 u74 74),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3488,(R Z7057 u74 74),(R u1 Z213 1)⟩,⟨(R Z1100 u24 24),Z4500,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2015,(R (R Z5367 u86 86) u96 96),Z2015,Z2015⟩,⟨(R u102 Z2787 102),Z6408,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3699,Z7348,(R u65 Z446 65)⟩,⟨Z1390,(R Z4757 u96 96),Z1390,Z1390⟩,⟨Z2242,(R Z5764 u36 36),Z2242,Z2242⟩,⟨(R u26 Z2980 26),Z6554,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z647 79),Z3877,Z7633,(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),(R Z5017 u36 36),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2390,Z5996,Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6704,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R u127 Z3298 127),Z6927,(R (R Z87 u74 74) u82 82)⟩,⟨(R Z938 u17 17),(R Z4232 u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u104 Z1862 104),(R (R Z5206 u84 84) u86 86),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2647,(R Z6156 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z270 u38 38),Z3539,(R Z7106 u74 74),(R Z270 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4544 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2073 104),(R Z5405 u86 86),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2850 127),Z6444,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3742,Z7426,(R u15 Z531 15)⟩,⟨(R u26 Z1407 26),(R Z4867 u36 36),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2278,(R Z5787 u36 36),Z2278,Z2278⟩,⟨(R u127 Z3049 127),Z6583,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,(R Z4008 u96 96),Z7662,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5052,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2467,Z6027,Z2467,Z2467⟩,⟨Z3200,(R Z6735 u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,Z6967,(R u65 Z126 65)⟩,⟨Z978,(R Z4299 u86 86),Z978,Z978⟩,⟨(R u102 Z1907 102),(R (R Z5267 u84 84) u96 96),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2695 u84 84),Z6260,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3595,(R Z7124 u74 74),(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z4628,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2135,(R Z5616 u36 36),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6477,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z579,Z3794,Z7465,Z579⟩,⟨Z1452,(R Z4924 u84 84),Z1452,Z1452⟩,⟨Z2315,Z5870,Z2315,Z2315⟩,⟨Z3091,Z6615,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z728 15),(R Z4058 u86 86),Z7686,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6063,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,Z6785,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3251 127),Z6836,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4126 u86 86),Z7730,(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5142 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6106 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3437,Z7007,(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),Z4454,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1968 102),(R Z5311 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2745 113),Z6314,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3649,Z7304,(R u88 Z393 88)⟩,⟨Z1364,Z4716,Z1364,Z1364⟩,⟨Z2197,(R Z5728 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2943 113),Z6528,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z615 u74 74),Z3858,Z7591,(R Z615 u74 74)⟩,⟨(R u26 Z1501 26),Z4988,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u106 Z2375 106),Z5972,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3117,Z6680,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3268 63),(R Z6889 u74 74),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4180,Z7838,(R u79 Z789 79)⟩,⟨(R u104 Z1849 104),Z5182,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2598 49),(R Z6130 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,(R Z7070 u74 74),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z4514 u36 36) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5372 u86 86) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2801 u86 86),Z6416,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3716,Z7359,(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),(R (R Z4774 u36 36) u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2261,(R Z5775 u36 36),Z2261,Z2261⟩,⟨(R u106 Z2997 106),Z6560,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z658 79),Z3881,Z7641,(R u79 Z658 79)⟩,⟨(R u26 Z1517 26),Z5030,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u102 Z2394 102),Z6007,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),Z6711,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,Z6934,(R u1 Z91 1)⟩,⟨Z960,(R Z4244 u84 84),Z960,Z960⟩,⟨Z1871,(R Z5245 u84 84),Z1871,Z1871⟩,⟨Z2665,(R Z6162 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z282 102),Z3563,(R Z7110 u74 74),(R u102 Z282 102)⟩,⟨Z1235,(R Z4552 u96 96),Z1235,Z1235⟩,⟨Z2083,(R Z5412 u86 86),Z2083,Z2083⟩,⟨Z2860,Z6448,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z545 79),Z3758,Z7432,(R u79 Z545 79)⟩,⟨Z1411,Z4896,Z1411,Z1411⟩,⟨(R u106 Z2282 106),Z5828,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z705,Z4028,Z7666,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5057 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2479 u40 40),(R Z6032 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3208,(R Z6746 u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,Z6973,(R u65 Z130 65)⟩,⟨(R u18 Z986 18),(R Z4308 u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5273 u36 36) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2699 u84 84),Z6275,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3615,(R Z7136 u74 74),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z4638,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u106 Z2167 106),(R Z5659 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6487,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z585,Z3813,Z7481,Z585⟩,⟨Z1478,(R Z4932 u84 84),Z1478,Z1478⟩,⟨Z2327,Z5902,Z2327,Z2327⟩,⟨Z3097,Z6623,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z734 15),(R Z4078 u96 96),Z7692,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3228,Z6807,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3255 127),Z6858,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4142,Z7766,(R u15 Z760 15)⟩,⟨Z1796,(R Z5149 u36 36),Z1796,Z1796⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6112 u74 74),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z194,Z3456,Z7029,Z194⟩,⟨(R u18 Z1083 18),Z4466,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1989,(R (R Z5352 u86 86) u96 96),Z1989,Z1989⟩,⟨Z2764,Z6336,Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3665,Z7333,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1371,Z4728,Z1371,Z1371⟩,⟨Z2212,(R Z5744 u96 96),Z2212,Z2212⟩,⟨(R u113 Z2953 113),Z6536,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3863,Z7623,(R u15 Z619 15)⟩,⟨(R u26 Z1505 26),(R Z5007 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u106 Z2381 106),Z5983,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3121,Z6688,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3272 63),(R Z6895 u74 74),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4190 u84 84) u86 86),Z7852,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1853,(R (R Z5195 u84 84) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2623 113),(R Z6136 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R Z7081 u74 74),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z4524 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2063 104),(R (R Z5378 u36 36) u86 86),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2826 63),Z6431,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u26 Z471 26),Z3725,Z7393,(R u26 Z471 26)⟩,⟨Z1399,(R (R Z4849 u36 36) u96 96),Z1399,Z1399⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5779 u36 36),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u106 Z3008 106),Z6566,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z671,Z3976,Z7646,Z671⟩,⟨Z1536,Z5035,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6014,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z6716,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,Z6938,(R u1 Z102 1)⟩,⟨(R Z964 u84 84),(R Z4266 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5256 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2672 u36 36),(R Z6168 u74 74),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z300,Z3575,(R Z7115 u74 74),Z300⟩,⟨(R u26 Z1242 26),(R Z4572 u36 36),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2105 u42 42),(R (R Z5598 u36 36) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6460,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3762,Z7440,(R u79 Z556 79)⟩,⟨Z1430,(R Z4905 u86 86),Z1430,Z1430⟩,⟨Z2288,Z5854,Z2288,Z2288⟩,⟨Z3068,Z6595,Z3068,Z3068⟩⟩,⟨⟨(R Z718 u74 74),Z4038,Z7678,(R Z718 u74 74)⟩,⟨(R Z1628 u24 24),(R Z5065 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2510 49),Z6044,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3213,Z6768,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z152,Z3393,Z6978,Z152⟩,⟨Z1026,(R Z4332 u36 36),Z1026,Z1026⟩,⟨(R u102 Z1956 102),(R Z5288 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2706 49),Z6284,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3619,(R Z7163 u74 74),Z353⟩,⟨(R u26 (R u18 Z1302 18) 26),Z4676,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u106 Z2174 106),(R Z5668 u36 36),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6494,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z590,Z3823,Z7568,Z590⟩,⟨Z1482,(R (R Z4941 u86 86) u96 96),Z1482,Z1482⟩,⟨Z2343,Z5930,Z2343,Z2343⟩,⟨Z3105,Z6655,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z741 15),Z4092,Z7699,(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5086 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2534 113),Z6083,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z6819,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3259 127),Z6875,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4158,Z7782,(R u15 Z764 15)⟩,⟨Z1812,(R Z5154 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2572 113),(R Z6121 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,Z7034,(R u1 Z206 1)⟩,⟨(R u18 Z1093 18),Z4482,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2002 u40 40),(R Z5360 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2777 u38 38),Z6348,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,Z7339,(R u1 Z415 1)⟩,⟨Z1382,(R Z4741 u36 36),Z1382,Z1382⟩,⟨Z2237,(R Z5749 u96 96),Z2237,Z2237⟩,⟨Z2965,Z6547,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z632 15),Z3873,Z7629,(R u15 Z632 15)⟩,⟨Z1509,(R Z5011 u96 96),Z1509,Z1509⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5990,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3127 63),Z6696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3292 127),(R Z6900 u74 74),(R u1 Z44 1)⟩,⟨(R u26 (R u18 Z879 18) 26),(R (R Z4212 u84 84) u96 96),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u104 Z1857 104),(R (R Z5200 u84 84) u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2634 113),(R Z6148 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z250,Z3527,(R Z7101 u74 74),Z250⟩,⟨Z1181,(R Z4538 u96 96),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5391 u86 86),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2841 127),Z6436,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3733,Z7422,(R u15 Z518 15)⟩,⟨Z1403,(R Z4862 u36 36),Z1403,Z1403⟩,⟨(R u106 Z2272 106),(R Z5783 u36 36),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u63 Z3024 63),Z6571,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,(R Z3986 u86 86),Z7651,Z682⟩,⟨(R (R Z1550 u86 86) u96 96),Z5047,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6022,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3191,Z6727,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,Z6944,(R u65 Z115 65)⟩,⟨Z969,(R Z4282 u86 86),Z969,Z969⟩,⟨(R u102 Z1899 102),(R (R Z5262 u84 84) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,Z6248,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z315 15),Z3589,(R Z7119 u74 74),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z4580 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2112 106),(R Z5606 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2886,Z6472,Z2886,Z2886⟩⟩,⟨⟨Z567,Z3767,Z7451,Z567⟩,⟨(R (R Z1444 u84 84) u90 90),Z4916,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2302,Z5859,Z2302,Z2302⟩,⟨Z3085,Z6607,Z3085,Z3085⟩⟩,⟨⟨(R Z722 u74 74),Z4048,Z7682,(R Z722 u74 74)⟩,⟨Z1659,(R Z5071 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2516 49),Z6056,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3218,Z6777,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3399,Z6983,(R Z164 u36 36)⟩,⟨(R Z1048 u17 17),Z4360,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1960 102),(R Z5301 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3635,(R Z7168 u74 74),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z4692,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5694,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u49 Z2921 49),Z6500,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z601,Z3829,Z7575,Z601⟩,⟨Z1492,(R Z4948 u86 86),Z1492,Z1492⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨Z3109,Z6663,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z745 79),Z4106,Z7721,(R u79 Z745 79)⟩,⟨(R u106 Z1753 106),(R Z5127 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2538 113),Z6091,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3240 63),Z6826,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35599 ok35599)
