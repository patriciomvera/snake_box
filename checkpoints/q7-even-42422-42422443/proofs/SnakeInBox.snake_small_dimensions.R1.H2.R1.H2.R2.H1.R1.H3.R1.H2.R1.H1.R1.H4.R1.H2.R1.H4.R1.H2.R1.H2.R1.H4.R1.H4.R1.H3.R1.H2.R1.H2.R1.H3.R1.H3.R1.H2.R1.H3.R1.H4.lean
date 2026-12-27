import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s21311 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85769423388688) (lf 155653) (lf 155653)) (node (lf 1351139265060618252) (lf 117655261151318) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1892519) (lf 9002839847275296391180) (lf 1892519) (lf 1892519)) (lf 3490127)) (node (node (lf 5301739535) (lf 864783497632940056) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 860288693830090772) (lf 35737953558581) (lf 35737953558581)) (node (lf 13724936101522781798452) (lf 90166128214052) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 89620666875920)) (node (node (lf 48932092846089) (lf 9298275991627431346204) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 122607894986800) (lf 581699) (lf 581699)) (node (lf 17249050861) (lf 1098976173398622258) (lf 17249050861) (lf 17249050861)) (lf 1135014318951071772)) (node (node (lf 6509830173) (lf 95665028595758) (lf 6509830173) (lf 6509830173)) (node (lf 51133398278219) (lf 765688905285599240) (lf 51133398278219) (lf 51133398278219)) (lf 3490073) (lf 102265521045562))) (node (node (node (lf 7158066364012550996100) (lf 95663954444304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446959) (lf 122606552645640) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846266603) (lf 8707628896098669903892) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 5570207763) (lf 83569326587928) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184553) (lf 122606552743972) (lf 136902151184553) (lf 136902151184553)) (node (lf 16712130791) (lf 93463186374698) (lf 16712130791) (lf 16712130791)) (lf 107215269134352)) (node (node (lf 3959644179) (lf 963870387090407478) (lf 3959644179) (lf 3959644179)) (node (lf 12175328519691862294538) (lf 122607492448306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2056431) (lf 136352529449080)) (node (node (lf 1400995) (lf 1116998268757737524) (lf 1400995) (lf 1400995)) (node (lf 1567320846489067548) (lf 93461709930504) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3309863) (lf 13087014990))) (node (node (node (lf 2617319431) (lf 1116994970222805008) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376418857106) (lf 129757338238984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1957999) (lf 1098959680724205588) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 10182836929063844724740) (lf 8043744270026546003992) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550758555) (lf 1098983323445657636) (lf 12550758555) (lf 12550758555)) (node (lf 13872528070710125068344) (lf 97862709297200) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 92369916723224)) (node (node (lf 86322065875085) (lf 11275206734) (lf 86322065875085) (lf 86322065875085)) (node (lf 16309215443) (lf 122607895281720) (lf 16309215443) (lf 16309215443)) (lf 8657969249) (lf 1116988373152940067)) (node (node (lf 100616656707719) (lf 100062001217590) (lf 100616656707719) (lf 100616656707719)) (node (lf 1925349) (lf 666609713886167052) (lf 1925349) (lf 1925349)) (lf 3522871) (lf 1117012565295038554))) (node (node (node (lf 11476787339) (lf 136347495694352) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 1004413776973873164) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718199347) (lf 909817289648767012) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 10268893319) (lf 1116985077034582044) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 1099000915765919782) (lf 516151) (lf 516151)) (node (lf 16846315707) (lf 111056580591664) (lf 16846315707) (lf 16846315707)) (lf 89620399128600)) (node (node (lf 1564833) (lf 95663954493486) (lf 1564833) (lf 1564833)) (node (lf 48934106488855) (lf 134155384815686) (lf 48934106488855) (lf 48934106488855)) (lf 3260681) (lf 136347495456820)) (node (node (lf 129205167022219) (lf 1116998268757852224) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315693637) (lf 765688908372852748) (lf 7315693637) (lf 7315693637)) (lf 3195205) (lf 783709901133381648)))) (node (node (node (node (lf 1106053) (lf 105564391079952) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 1117012562409160794) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711999657) (lf 9003074034455920082956) (lf 16711999657) (lf 16711999657)) (lf 3293523)) (node (node (lf 11745222795) (lf 92369178066968) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 122605479182356) (lf 66524816023607) (lf 66524816023607)) (node (lf 139104933028069) (lf 9003074047650059616292) (lf 139104933028069) (lf 139104933028069)) (lf 13087604752)) (node (node (lf 84628054252200188107194376) (lf 100066832859188) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 122609103093808) (lf 1728707) (lf 1728707)) (node (lf 1056887) (lf 8707809059874974351416) (lf 1056887) (lf 1056887)) (lf 100066833752118)) (node (node (lf 4362346513) (lf 1135002771931398190) (lf 4362346513) (lf 4362346513)) (node (lf 104576584825608357357961242) (lf 76971719622664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077) (lf 105564055650368))) (node (node (node (lf 2483101701) (lf 100059182432272) (lf 2483101701) (lf 2483101701)) (node (lf 7583703057) (lf 12818186248) (lf 7583703057) (lf 7583703057)) (node (lf 16040943787) (lf 81368424251412) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 12013707411) (lf 819738702581776408) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 1004403882979688484) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16577880247) (lf 6789203553321033809962) (lf 16577880247) (lf 16577880247)) (lf 117660831105040)) (node (node (lf 12550627467) (lf 1135007172930797622) (lf 12550627467) (lf 12550627467)) (node (lf 1941707) (lf 122607492595762) (lf 1941707) (lf 1941707)) (lf 2023647) (lf 819750800632234030)) (node (node (lf 92370051022980) (lf 117654187327540) (lf 92370051022980) (lf 92370051022980)) (node (lf 778319) (lf 4563795976) (lf 778319) (lf 778319)) (lf 3457327) (lf 138549404860494))) (node (node (node (lf 11208417415) (lf 105559559241744) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 860277698176778252) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040943791) (lf 8707610890496253411364) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 10268876947) (lf 981868288093667352) (lf 10268876947) (lf 10268876947)) (node (lf 16980123835) (lf 1004400584578973734) (lf 16980123835) (lf 16980123835)) (node (lf 16712114361) (lf 101160975794224) (lf 16712114361) (lf 16712114361)) (lf 107212584681496)) (node (node (lf 10805813397) (lf 1117010366607327318) (lf 10805813397) (lf 10805813397)) (node (lf 133605361377491) (lf 122609103093828) (lf 133605361377491) (lf 133605361377491)) (lf 17249050817) (lf 1135002774548742190)) (node (node (lf 8486285992611741450374) (lf 1116992771199860790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351)) (lf 3473723) (lf 10939662432))) (node (node (node (lf 13624500363) (lf 1135043453861691408) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 122604942491660) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443662515) (lf 1098968476816900132) (lf 16443662515) (lf 16443662515)) (lf 3473789)) (node (node (lf 14429642899) (lf 819740897712701468) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 860288695306485802) (lf 1564855) (lf 1564855)) (node (lf 68727732019293) (lf 1062964968028782640) (lf 68727732019293) (lf 68727732019293)) (lf 1134996726496591896)) (node (node (lf 1564827) (lf 819750797209681966) (lf 1564827) (lf 1564827)) (node (lf 135254830145746) (lf 1062972121162809418) (lf 135254830145746) (lf 135254830145746)) (lf 3375377) (lf 963877534855512118)) (node (node (lf 1053944578863022218) (lf 9150566950839874437184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6778560549) (lf 828739301008605196) (lf 6778560549) (lf 6778560549)) (lf 3342661) (lf 864774695634010128)))) (node (node (node (node (lf 1597573) (lf 11275206672) (lf 1597573) (lf 1597573)) (node (lf 855780147877691534) (lf 138546787516512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1876137) (lf 6789140490831622602772) (lf 1876137) (lf 1876137)) (lf 3490135)) (node (node (lf 26939175854089) (lf 783709905562746904) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279119897) (lf 1062954525352886292) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135043461982863588) (lf 91264163119142) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086654480)) (node (node (lf 87971199107220) (lf 117659019165748) (lf 87971199107220) (lf 87971199107220)) (node (lf 1459221259480481796) (lf 14966030384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 974959) (lf 6174736452) (lf 974959) (lf 974959)) (lf 13087604814)) (node (node (lf 12953329821) (lf 1116992771199516724) (lf 12953329821) (lf 12953329821)) (node (lf 1126021967331868826) (lf 828743699054886920) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473695) (lf 105564055797824))) (node (node (node (lf 4630618117) (lf 136347495333904) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 105015708942344) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224444023324234301610) (lf 1062930883168043028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467)) (node (node (lf 12013756563) (lf 864774696573861912) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 1004413778584485924) (lf 67623924949019) (lf 67623924949019)) (node (lf 9150697582724241866934) (lf 1062942977796276266) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087014928)) (node (node (lf 51129237069837) (lf 105564391194688) (lf 51129237069837) (lf 51129237069837)) (node (lf 12322920488879339945998) (lf 1099000916571226162) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445859000902036996286) (lf 107214061289518)) (node (node (lf 125355399856260) (lf 1117012562409111604) (lf 125355399856260) (lf 125355399856260)) (node (lf 106390194929471084095537184) (lf 828760191729549320) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162419) (lf 117658683834454))) (node (node (node (lf 1188959098322862084) (lf 136347495546896) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638464533) (lf 105012756086796) (lf 31339638464533) (lf 31339638464533)) (node (lf 13577380161132323242032) (lf 765702101304426532) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3375481)) (node (node (lf 10268876933) (lf 83570400690200) (lf 10268876933) (lf 10268876933)) (node (lf 16913006778) (lf 122606687125542) (lf 16913006778) (lf 16913006778)) (node (lf 8389615707) (lf 4698177584) (lf 8389615707) (lf 8389615707)) (lf 878304192119652376)) (node (node (lf 270359) (lf 1117012565630582874) (lf 270359) (lf 270359)) (node (lf 1720468) (lf 129755190755396) (lf 1720468) (lf 1720468)) (lf 3187075) (lf 119857706909748)) (node (node (lf 11342766245) (lf 1116994970222968890) (lf 11342766245) (lf 11342766245)) (node (lf 1990891) (lf 738667310608580620) (lf 1990891) (lf 1990891)) (lf 3375425) (lf 138549404860512))) (node (node (node (lf 1140957189) (lf 8043483061248158040088) (lf 1140957189) (lf 1140957189)) (node (lf 100617327796375) (lf 860277698713649172) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846315699) (lf 828752497295687716) (lf 16846315699) (lf 16846315699)) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 1116978477548339228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705568816) (lf 122606955577386) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 14020102025499227619420) (lf 129749620588592) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 89620667072540)) (node (node (lf 1826967) (lf 9150422825756193669166) (lf 1826967) (lf 1826967)) (node (lf 66526963769431) (lf 1062972121699680338) (lf 66526963769431) (lf 66526963769431)) (lf 3522833) (lf 107214598438966)) (node (node (lf 7315267627) (lf 117654187327566) (lf 7315267627) (lf 7315267627)) (node (lf 16443613413) (lf 76971719917580) (lf 16443613413) (lf 16443613413)) (lf 3293511) (lf 83569326358544)))) (node (node (node (node (lf 1335435) (lf 819750793317302288) (lf 1335435) (lf 1335435)) (node (lf 4362477615) (lf 122604941836296) (lf 4362477615) (lf 4362477615)) (node (lf 7315742795) (lf 747678905225494548) (lf 7315742795) (lf 7315742795)) (lf 3391835)) (node (node (lf 10035244966473436872712) (lf 864774695634239512) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 136902151184567) (lf 1004393987374891044) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986798647) (lf 8707691956389057855526) (lf 7986798647) (lf 7986798647)) (lf 107214866432016)) (node (node (lf 101165808427156) (lf 136350717116468) (lf 101165808427156) (lf 101165808427156)) (node (lf 12027736550504384708614) (lf 860288695843356722) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2105583) (lf 13087604832)) (node (node (lf 319523) (lf 963875879145439284) (lf 319523) (lf 319523)) (node (lf 53332555816989) (lf 828752495148040200) (lf 53332555816989) (lf 53332555816989)) (lf 3260709) (lf 1116998271643877440))) (node (node (node (lf 10000375941) (lf 1116992771199516688) (lf 10000375941) (lf 10000375941)) (node (lf 133603213631667) (lf 14965850120) (lf 133603213631667) (lf 133603213631667)) (node (lf 13429788193594314408036) (lf 8707664924895688933396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375473)) (node (node (lf 29139004497941) (lf 9150449835259330035736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 122606553071652) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13872528070710259515448) (lf 97861098684464) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 136352529055760)) (node (node (lf 10477894764999764770828) (lf 105564391473216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12470512453668972421186) (lf 1004413779926663224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658067521) (lf 95668451147822)) (node (node (lf 10847144912192639614982) (lf 136347495825460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 942181) (lf 1098979471933243400) (lf 942181) (lf 942181)) (lf 3359031) (lf 1135024766928781398))) (node (node (node (lf 9597722763) (lf 119853210615824) (lf 9597722763) (lf 9597722763)) (node (lf 11363446580124630417428) (lf 1004403881369075724) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1657395039200706608) (lf 801730896981262372) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3473785)) (node (node (lf 3691192343) (lf 92369446141980) (lf 3691192343) (lf 3691192343)) (node (lf 16913006748) (lf 122606687289382) (lf 16913006748) (lf 16913006748)) (node (lf 16980599019) (lf 134148203774000) (lf 16980599019) (lf 16980599019)) (lf 963859940656201752)) (node (node (lf 86441664369572614215221262) (lf 136350717116528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1761367) (lf 12818513990) (lf 1761367) (lf 1761367)) (lf 3326211) (lf 10939662388)) (node (node (lf 1400875) (lf 1116994970223116346) (lf 1400875) (lf 1400875)) (node (lf 1990819) (lf 765688905688498188) (lf 1990819) (lf 1990819)) (lf 3506497) (lf 138549404860528))) (node (node (node (lf 10537246853) (lf 9297861658262689251352) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925142) (lf 860280997248581652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68727597867061) (lf 1062939679261229092) (lf 68727597867061) (lf 68727597867061)) (lf 3506559)) (node (node (lf 31338296188949) (lf 9150566931048665137180) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526433) (lf 1099000916034355242) (lf 12953526433) (lf 12953526433)) (node (lf 16980599029) (lf 8707691962986127622194) (lf 16980599029) (lf 16980599029)) (lf 89620667432988)) (node (node (lf 1318945) (lf 9150449847353957941294) (lf 1318945) (lf 1318945)) (node (lf 1549304248956297302) (lf 129757338239068) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326229) (lf 102265520767034)) (node (node (lf 3288637453) (lf 7516979278) (lf 3288637453) (lf 3288637453)) (node (lf 7986798663) (lf 6789203536828359393292) (lf 7986798663) (lf 7986798663)) (lf 3293515) (lf 92369445945360))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142608) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1117010363385905238) (lf 1433647) (lf 1433647)) (node (lf 16040911015) (lf 76971720081420) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 5301723147) (lf 92369177919512) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 1004403881905946644) (lf 31339772813337) (lf 31339772813337)) (node (lf 139104933028083) (lf 1062939679261392932) (lf 139104933028083) (lf 139104933028083)) (lf 11274575888)) (node (node (lf 84626873552489231146975240) (lf 819750800967778350) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 12818350128) (lf 614467) (lf 614467)) (node (lf 16980549869) (lf 9003074055346641010738) (lf 16980549869) (lf 16980549869)) (lf 95668787241006)) (node (node (lf 2214797329) (lf 1116988373153349678) (lf 2214797329) (lf 2214797329)) (node (lf 67626206978123) (lf 76969035268104) (lf 67626206978123) (lf 67626206978123)) (lf 3375389) (lf 1116994973108994106))) (node (node (node (lf 1089541) (lf 95665028186128) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 105014500835336) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906726091) (lf 9002776801278559600660) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 5570453523) (lf 83570400329752) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184537) (lf 860285396368900132) (lf 136902151184537) (lf 136902151184537)) (node (lf 16712130775) (lf 93464394334250) (lf 16712130775) (lf 16712130775)) (lf 10939383824)) (node (node (lf 6107389979) (lf 100066833203254) (lf 6107389979) (lf 6107389979)) (node (lf 15772377291) (lf 1004413779524010034) (lf 15772377291) (lf 15772377291)) (lf 2056415) (lf 138549740724348)) (node (node (lf 1466531) (lf 1135012667535654964) (lf 1466531) (lf 1466531)) (node (lf 794719) (lf 1062942977795899400) (lf 794719) (lf 794719)) (lf 3326247) (lf 10939662414))) (node (node (node (lf 4764803079) (lf 105558351282192) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 134153237331976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7584211023) (lf 9003074038853966594068) (lf 7584211023) (lf 7584211023)) (lf 3506545)) (node (node (lf 10182836931262867980292) (lf 963853889584152600) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845856939) (lf 1099000915631702052) (lf 16845856939) (lf 16845856939)) (node (lf 16712130805) (lf 1062947375842476080) (lf 16712130805) (lf 16712130805)) (lf 107213659242520)) (node (node (lf 10537361557) (lf 138549740404814) (lf 10537361557) (lf 10537361557)) (node (lf 14430134419) (lf 1062972119954849848) (lf 14430134419) (lf 14430134419)) (lf 8657969217) (lf 1116988376039227438)) (node (node (lf 100617059360903) (lf 963870383332311094) (lf 100617059360903) (lf 100617059360903)) (node (lf 1990885) (lf 6789068428839538032652) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 1117012562409111619))) (node (node (node (lf 13624270987) (lf 138546787385360) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1004418175020449804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577896691) (lf 90165859450916) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 12282175639) (lf 783712102304301084) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 105014769352746) (lf 516143) (lf 516143)) (node (lf 16846250203) (lf 1062960569982206000) (lf 16846250203) (lf 16846250203)) (lf 107212585173016)) (node (node (lf 1826977) (lf 95665028235310) (lf 1826977) (lf 1826977)) (node (lf 65426780905495) (lf 1004418179181199434) (lf 65426780905495) (lf 65426780905495)) (lf 3293449) (lf 136352529055796)) (node (node (lf 837765199679471754) (lf 963875879816708160) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315693605) (lf 8707628891700623392780) (lf 7315693605) (lf 7315693605)) (lf 3227973) (lf 83566373568528)))) (node (node (node (node (lf 1138821) (lf 11274928144) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 1117012562409291866) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892521) (lf 6272631656766815633428) (lf 1892521) (lf 1892521)) (lf 3342675)) (node (node (lf 11745222791) (lf 92369178198040) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 105013293285396) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980582645) (lf 765703199339659302) (lf 16980582645) (lf 16980582645)) (lf 95668450738192)) (node (node (lf 101715094462613) (lf 102265856147508) (lf 101715094462613) (lf 101715094462613)) (node (lf 178127595151426) (lf 115461539381296) (lf 178127595151426) (lf 178127595151426)) (node (lf 1056879) (lf 1062950674377670712) (lf 1056879) (lf 1056879)) (lf 105564391891008)) (node (node (lf 6509830161) (lf 9298276001523035996206) (lf 6509830161) (lf 6509830161)) (node (lf 120410684874907) (lf 1062926485121237000) (lf 120410684874907) (lf 120410684874907)) (lf 3522845) (lf 107215269249088))) (node (node (node (lf 4630585349) (lf 105557411659792) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446929) (lf 14965669896) (lf 62126769446929) (lf 62126769446929)) (node (lf 16846250187) (lf 81368558469140) (lf 16846250187) (lf 16846250187)) (lf 3490145)) (node (node (lf 14161191059) (lf 9150404799263056248856) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 105014366863396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781975) (lf 8707691958588081111082) (lf 16577781975) (lf 16577781975)) (lf 119857706909712)) (node (node (lf 14698111115) (lf 963872586113663034) (lf 14698111115) (lf 14698111115)) (node (lf 1663117) (lf 1062954527366152242) (lf 1663117) (lf 1663117)) (lf 2023615) (lf 837765199141748782)) (node (node (lf 125355601207458) (lf 1117010363385823284) (lf 125355601207458) (lf 125355601207458)) (node (lf 1827035) (lf 5905973256) (lf 1827035) (lf 1827035)) (lf 3506479) (lf 981902379597906006))) (node (node (node (lf 13745036271623) (lf 105560632983568) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140480991253) (lf 1004392886252634124) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040911023) (lf 765702099828031524) (lf 16040911023) (lf 16040911023)) (lf 3309941)) (node (node (lf 10537312403) (lf 981868289167409176) (lf 10537312403) (lf 10537312403)) (node (lf 16980074653) (lf 860288695038050342) (lf 16980074653) (lf 16980074653)) (node (lf 17249018041) (lf 101161244229680) (lf 17249018041) (lf 17249018041)) (lf 819744752580083736)) (node (node (lf 10805813389) (lf 1135024765116842070) (lf 10805813389) (lf 10805813389)) (node (lf 8929206034056095482002) (lf 122609640030276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018049) (lf 102265520603188)) (node (node (lf 8486322021408760414342) (lf 1116992771199991862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1990887) (lf 738667307924226060) (lf 1990887) (lf 1990887)) (lf 3506491) (lf 13087146080))) (node (node (node (lf 7453250302387237781643) (lf 756690509505986584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 1062972117002059788) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577880275) (lf 6789203550022498926628) (lf 16577880275) (lf 16577880275)) (lf 3506557)) (node (node (lf 12282159239) (lf 864776894657495068) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1004403883382341674) (lf 1564847) (lf 1564847)) (node (lf 70926889558125) (lf 6174736432) (lf 70926889558125) (lf 70926889558125)) (lf 92369916755996)) (node (node (lf 1826971) (lf 9150404811357684154414) (lf 1826971) (lf 1826971)) (node (lf 122060220809366) (lf 1099000918181838922) (lf 122060220809366) (lf 122060220809366)) (lf 3408145) (lf 100066497658934)) (node (node (lf 8633913991695749628042) (lf 105560633245760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1941733) (lf 76970377740300) (lf 1941733) (lf 1941733)) (lf 3162439) (lf 83568118398992)))) (node (node (node (node (lf 1138823) (lf 136350717116432) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 1135043453861691488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2039977) (lf 738671708655091732) (lf 2039977) (lf 2039977)) (lf 3211609)) (node (node (lf 18143082815497) (lf 9150368770466037219352) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023577) (lf 1098983322371915796) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023543) (lf 1062940778772693030) (lf 2023543) (lf 2023543)) (lf 100066497314832)) (node (node (lf 828750302635278484) (lf 119858042454068) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459221259480481796) (lf 129755190755376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 115457138689183988937637950) (lf 129749620555844) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 117659019796566)) (node (node (lf 12953329817) (lf 102261024309300) (lf 12953329817) (lf 12953329817)) (node (lf 1126021967331803290) (lf 1062930883167813640) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490079) (lf 107215269396544))) (node (node (node (lf 2483200005) (lf 864791188308672528) (lf 2483200005) (lf 2483200005)) (node (lf 63225878454323) (lf 122607894986760) (lf 63225878454323) (lf 63225878454323)) (node (lf 1941613) (lf 1098959680723877908) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 14161240211) (lf 7896071238244798824472) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 945860936114782244) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2039929) (lf 1098971775352111146) (lf 2039929) (lf 2039929)) (lf 10939662352)) (node (node (lf 18143888187405) (lf 963875884648546368) (lf 18143888187405) (lf 18143888187405)) (node (lf 12322920488879339913230) (lf 105015709040696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8658067577) (lf 963865988708352046)) (node (node (lf 1368103) (lf 7516979252) (lf 1368103) (lf 1368103)) (node (lf 12987084341976450695200) (lf 97862440861704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309875) (lf 117660831318102))) (node (node (node (lf 1188963496369373188) (lf 117654187327504) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64325255864357) (lf 860285394758287372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1657386792662171696) (lf 765702102512386084) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3408249)) (node (node (lf 10537312389) (lf 1116976278525444120) (lf 10537312389) (lf 10537312389)) (node (lf 138551351525532) (lf 122606687141926) (lf 138551351525532) (lf 138551351525532)) (node (lf 8389615675) (lf 5906137136) (lf 8389615675) (lf 8389615675)) (lf 864780748853870616)) (node (node (lf 270351) (lf 11275206752) (lf 270351) (lf 270351)) (node (lf 16376283284) (lf 129757338239044) (lf 16376283284) (lf 16376283284)) (lf 3219847) (lf 119859854393396)) (node (node (lf 12416524455) (lf 9150548933142830039098) (lf 12416524455) (lf 12416524455)) (node (lf 1925315) (lf 738667310877016076) (lf 1925315) (lf 1925315)) (lf 3408193) (lf 138551552344160))) (node (node (node (lf 1946296333) (lf 702645111196188696) (lf 1946296333) (lf 1946296333)) (node (lf 135801968418983) (lf 1004392886789505044) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309182643) (lf 8707691955289546227748) (lf 16309182643) (lf 16309182643)) (lf 3408255)) (node (node (lf 1253401) (lf 819740901605031964) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705568800) (lf 105014769680426) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 14020102025499227553884) (lf 134148203970608) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 89620667285532)) (node (node (lf 1564815) (lf 7896071250339426730030) (lf 1564815) (lf 1564815)) (node (lf 53332287348761) (lf 129755190755416) (lf 53332287348761) (lf 53332287348761)) (lf 3195157) (lf 1116992774085738550)) (node (node (lf 2885984269) (lf 1117010363385823310) (lf 2885984269) (lf 2885984269)) (node (lf 15906676901) (lf 76971988353036) (lf 15906676901) (lf 15906676901)) (lf 3342663) (lf 83570400100368)))) (node (node (node (node (lf 1597579) (lf 837765192095219728) (lf 1597579) (lf 1597579)) (node (lf 3288719377) (lf 105013292728328) (lf 3288719377) (lf 3288719377)) (node (lf 7315742763) (lf 765693303735009300) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 1204243) (lf 83568118628376) (lf 1204243) (lf 1204243)) (node (lf 101717107875993) (lf 860280998322323492) (lf 101717107875993) (lf 101717107875993)) (node (lf 7986667575) (lf 801734195516145706) (lf 7986667575) (lf 7986667575)) (lf 105557411520528)) (node (node (lf 1269787) (lf 138549740404788) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 1004403883919212594) (lf 1663051) (lf 1663051)) (lf 2105567) (lf 11275624560)) (node (node (lf 417827) (lf 981890277923356724) (lf 417827) (lf 417827)) (node (lf 68725718605853) (lf 90165859352584) (lf 68725718605853) (lf 68725718605853)) (lf 3309861) (lf 1116999922857476160))) (node (node (node (lf 11074117765) (lf 1135007169977434128) (lf 11074117765) (lf 11074117765)) (node (lf 837769598262853778) (lf 122609640030216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980484331) (lf 8707691946493453205524) (lf 16980484331) (lf 16980484331)) (lf 3408241)) (node (node (lf 29138736029701) (lf 963853888912998424) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550824107) (lf 122606553104420) (lf 12550824107) (lf 12550824107)) (node (lf 113643749955258445950812216) (lf 97861232902192) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138549404860432)) (node (node (lf 10478164982626875818004) (lf 1116998271979421760) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12470512451469747699730) (lf 1004418177973239864) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8658034801) (lf 107214061436974)) (node (node (lf 100617059377319) (lf 1135043453861691444) (lf 100617059377319) (lf 100617059377319)) (node (lf 942183) (lf 5906137096) (lf 942183) (lf 942183)) (lf 3408183) (lf 119859854442586))) (node (node (node (lf 10403029131) (lf 119854284357648) (lf 10403029131) (lf 10403029131)) (node (lf 11363716797751741530132) (lf 105012756250636) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990771) (lf 828752495148138532) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 5838675991) (lf 864783497901375516) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 1062954526560845862) (lf 1564735) (lf 1564735)) (node (lf 16980599003) (lf 5906153520) (lf 16980599003) (lf 16980599003)) (lf 963877532842246168)) (node (node (lf 1319067) (lf 138549740404848) (lf 1319067) (lf 1319067)) (node (lf 48934106587207) (lf 14965997638) (lf 48934106587207) (lf 48934106587207)) (lf 3350935) (lf 13087146036)) (node (node (lf 3959808043) (lf 1116994970223247418) (lf 3959808043) (lf 3959808043)) (node (lf 8929278100447367282850) (lf 6567806579146423091212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881) (lf 138551552344176))) (node (node (node (lf 85771370446980) (lf 92369177706520) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651826838) (lf 105013292957716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528306044981) (lf 1098968476817063972) (lf 66528306044981) (lf 66528306044981)) (lf 3539327)) (node (node (lf 31337759285257) (lf 85769423945756) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559289) (lf 105015306240048) (lf 17248559289) (lf 17248559289)) (node (lf 16980599021) (lf 9002839868166017318962) (lf 16980599021) (lf 16980599021)) (lf 107212853477404)) (node (node (lf 2214830105) (lf 1116988373153202222) (lf 2214830105) (lf 2214830105)) (node (lf 1549291054346977304) (lf 1099008066416705644) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3375385) (lf 963877535123947578)) (node (node (lf 7315267621) (lf 136347495694414) (lf 7315267621) (lf 7315267621)) (node (lf 6912794663) (lf 8707664920497642422284) (lf 6912794663) (lf 6912794663)) (lf 3359055) (lf 783712100156669968))))) (node (node (node (node (node (lf 155655) (lf 95668786282512) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169870) (lf 1117010363386036310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577781927) (lf 1062926485121859596) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 5301723143) (lf 963862689435271192) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136309) (lf 105013293121556) (lf 66524279136309) (lf 66524279136309)) (node (lf 16712114419) (lf 1098968476817227812) (lf 16712114419) (lf 16712114419)) (lf 11275624464)) (node (node (lf 84628054252200188107210772) (lf 95668786823214) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 680003) (lf 14965833776) (lf 680003) (lf 680003)) (node (lf 1153060609606975724) (lf 1062950674377506872) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 107214062026798)) (node (node (lf 4362346521) (lf 1135002771931267118) (lf 4362346521) (lf 4362346521)) (node (lf 51133398212635) (lf 828739301008310280) (lf 51133398212635) (lf 51133398212635)) (lf 3391773) (lf 1116999922454822970))) (node (node (node (lf 872488965) (lf 1116988373152940048) (lf 872488965) (lf 872488965)) (node (lf 4362477585) (lf 122606686879752) (lf 4362477585) (lf 4362477585)) (node (lf 15906726059) (lf 801722100888240148) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 10134659219) (lf 1116976278525083672) (lf 10134659219) (lf 10134659219)) (node (lf 136901614182553) (lf 1004400584444756004) (lf 136901614182553) (lf 136901614182553)) (node (lf 16712130743) (lf 1062942977795948586) (lf 16712130743) (lf 16712130743)) (lf 13086867472)) (node (node (lf 12550643867) (lf 100066833334326) (lf 12550643867) (lf 12550643867)) (node (lf 14698504331) (lf 1004418177570586674) (lf 14698504331) (lf 14698504331)) (lf 2056383) (lf 138551552704636)) (node (node (lf 1351717) (lf 6443089972) (lf 1351717) (lf 1351717)) (node (lf 778331) (lf 97859890708488) (lf 778331) (lf 778331)) (lf 3391789) (lf 13087146062))) (node (node (node (lf 4765048839) (lf 963875879145439248) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 134155384815624) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584210991) (lf 747687701318516772) (lf 7584210991) (lf 7584210991)) (lf 3539313)) (node (node (lf 10182836931263069331460) (lf 963853890657894424) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227823600260169882) (lf 105014500917286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712130745) (lf 1098976173398310960) (lf 16712130745) (lf 16712130745)) (lf 783715955561054232)) (node (node (lf 10537361549) (lf 117659019247702) (lf 10537361549) (lf 10537361549)) (node (lf 16309248211) (lf 1099000916973879352) (lf 16309248211) (lf 16309248211)) (lf 8657838145) (lf 1116988373153112110)) (node (node (lf 6715398561535624495238) (lf 9150566945342316298294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1876163) (lf 666609716570521612) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 1117012567442522202))) (node (node (node (lf 11476885643) (lf 136347495825424) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 105012756414476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846332147) (lf 90166127886372) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 14429659287) (lf 783712103512260636) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 860285396771553322) (lf 1581247) (lf 1581247)) (node (lf 16846119099) (lf 1098989367538040880) (lf 16846119099) (lf 16846119099)) (lf 1116982327987077144)) (node (node (lf 1269911) (lf 1116988373152989230) (lf 1269911) (lf 1269911)) (node (lf 103367511432038939215151126) (lf 111063492919370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217) (lf 138551552344116)) (node (node (lf 1053944579064422562) (lf 963875880890449984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852564549) (lf 9002776796880513089548) (lf 7852564549) (lf 7852564549)) (lf 3260741) (lf 819738698689216528)))) (node (node (node (node (lf 1204357) (lf 117659019165712) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 9298276025712291807322) (lf 131403384971407) (lf 131403384971407)) (node (lf 2040037) (lf 738671705970737172) (lf 2040037) (lf 2040037)) (lf 3359063)) (node (node (lf 95667109314694) (lf 1116985076766146584) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953542169) (lf 122605479329812) (lf 35737953542169) (lf 35737953542169)) (node (lf 16712114405) (lf 801731996492890150) (lf 16712114405) (lf 16712114405)) (lf 107214061027344)) (node (node (lf 101715631349909) (lf 105564391079988) (lf 101715631349909) (lf 101715631349909)) (node (lf 178125514752004) (lf 5906096176) (lf 178125514752004) (lf 178125514752004)) (node (lf 1007735) (lf 1062950674377703480) (lf 1007735) (lf 1007735)) (lf 107215269986368)) (node (node (lf 6510092321) (lf 864791188308672564) (lf 6510092321) (lf 6510092321)) (node (lf 1126021967331868874) (lf 738671705165299720) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359007) (lf 963875884313002048))) (node (node (node (lf 1409392645) (lf 6442876944) (lf 1409392645) (lf 1409392645)) (node (lf 11216124835161333678096) (lf 105015306240008) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16846250155) (lf 81369766428692) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 12013723795) (lf 837753101091291160) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628641944) (lf 122606552907812) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16577781943) (lf 9002839863767970807850) (lf 16577781943) (lf 16577781943)) (lf 119859854393360)) (node (node (lf 14698373275) (lf 102265856458810) (lf 14698373275) (lf 14698373275)) (node (lf 1941645) (lf 1062972119552196658) (lf 1941645) (lf 1941645)) (lf 1958111) (lf 864786796906020910)) (node (node (lf 1026913085091496068) (lf 119853210615860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1827031) (lf 129749620228104) (lf 1827031) (lf 1827031)) (lf 3522863) (lf 117658683703382))) (node (node (node (lf 13745036271621) (lf 1116998268757737488) (lf 13745036271621) (lf 13745036271621)) (node (lf 64324987412517) (lf 860278797688422412) (lf 64324987412517) (lf 64324987412517)) (node (lf 131407344877742) (lf 6789167521225479897124) (lf 131407344877742) (lf 131407344877742)) (lf 3252619)) (node (node (lf 86321931657349) (lf 9150566928849641881624) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980123805) (lf 1004403883113906214) (lf 16980123805) (lf 16980123805)) (node (lf 1153058410315284664) (lf 1062950674377408560) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 878301993096364056)) (node (node (lf 10537312397) (lf 119858042503258) (lf 10537312397) (lf 10537312397)) (node (lf 16443400341) (lf 14965997636) (lf 16443400341) (lf 16443400341)) (lf 141304157634752) (lf 105564055535668)) (node (node (lf 8486322024707295297670) (lf 1135007169977909302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892547) (lf 6789140486433576091660) (lf 1892547) (lf 1892547)) (lf 3522875) (lf 136350381572192))) (node (node (node (lf 1155085) (lf 702645108243398680) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1098983321835044876) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577880243) (lf 801730899531415588) (lf 16577880243) (lf 16577880243)) (lf 3539325)) (node (node (lf 14429642887) (lf 85768349843484) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 105014769516586) (lf 1581121) (lf 1581121)) (node (lf 68727329366109) (lf 129749620555824) (lf 68727329366109) (lf 68727329366109)) (lf 107213659275292)) (node (node (lf 1237135) (lf 837765194645454894) (lf 1237135) (lf 1237135)) (node (lf 1108007568553951382) (lf 115461539430482) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457297) (lf 107214598307894)) (node (node (lf 3288686629) (lf 1116998268757999680) (lf 3288686629) (lf 3288686629)) (node (lf 2007269) (lf 909804095509233676) (lf 2007269) (lf 2007269)) (lf 3211591) (lf 963853888912556048)))) (node (node (node (node (lf 1204359) (lf 138549740404752) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 1135043453861691504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354878750888) (lf 8707601874500905631764) (lf 136354878750888) (lf 136354878750888)) (lf 3277145)) (node (node (lf 26939175837705) (lf 819738698689445912) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719529) (lf 1099000914557960212) (lf 106115288719529) (lf 106115288719529)) (node (lf 8121147479) (lf 1098969576328527910) (lf 8121147479) (lf 8121147479)) (lf 107214597963792)) (node (node (lf 101165338640532) (lf 11275075636) (lf 101165338640532) (lf 101165338640532)) (node (lf 56630687948871) (lf 134153237332016) (lf 56630687948871) (lf 56630687948871)) (node (lf 2105595) (lf 1099008059235991620) (lf 2105595) (lf 2105595)) (lf 119859855032410)) (node (node (lf 105563922071704) (lf 1116994970222805044) (lf 105563922071704) (lf 105563922071704)) (node (lf 9224371956382669815962) (lf 765702099425329160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847) (lf 105564055928896))) (node (node (node (lf 4630683653) (lf 100062001020944) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 12818350088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584194661) (lf 6789203541226405904404) (lf 7584194661) (lf 7584194661)) (lf 3244397)) (node (node (lf 14161436819) (lf 864774697781821464) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 1004418176631062564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66528305946681) (lf 9003074050948594499626) (lf 66528305946681) (lf 66528305946681)) (lf 13087146000)) (node (node (lf 51129505521677) (lf 981890283158061120) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728595) (lf 122607895085112) (lf 1728595) (lf 1728595)) (lf 8658067569) (lf 963877534318641198)) (node (node (lf 56628540137479) (lf 136347495694388) (lf 56628540137479) (lf 56628540137479)) (node (lf 12987084341976450662432) (lf 1062947375842476040) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391797) (lf 1117010366271782998))) (node (node (node (lf 5033271307) (lf 117655261069328) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864341) (lf 1004400582834143244) (lf 64325255864341) (lf 64325255864341)) (node (lf 13577380161132323242032) (lf 8707628904894762926116) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3424633)) (node (node (lf 702645114753925252) (lf 1134990677303361560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138551351525532) (lf 1004413778718703654) (lf 138551351525532) (lf 138551351525532)) (node (lf 8255135803) (lf 6174572592) (lf 8255135803) (lf 8255135803)) (lf 878307490654584856)) (node (node (lf 221207) (lf 136350717116512) (lf 221207) (lf 221207)) (node (lf 16376283284) (lf 134153237332036) (lf 16376283284) (lf 16376283284)) (lf 3285391) (lf 10939531316)) (node (node (lf 12416524453) (lf 9150566947541339553850) (lf 12416524453) (lf 12416524453)) (node (lf 1925283) (lf 8707601870102859120652) (lf 1925283) (lf 1925283)) (lf 3440961) (lf 136350381572208))) (node (node (node (lf 9887580933094851559428) (lf 702645112269930520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 860278798225293332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224480056519836713138) (lf 9002839860469435924516) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023)) (node (node (lf 48929945346069) (lf 1116978477548552220) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806492703664705503264) (lf 122606955724842) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 14020102025498824900700) (lf 1099008059235991600) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 963877533110681628)) (node (node (lf 1826959) (lf 8043645202929371578414) (lf 1826959) (lf 1826959)) (node (lf 66526426882073) (lf 129757338239064) (lf 66526426882073) (lf 66526426882073)) (lf 3277077) (lf 1116999922186387510)) (node (node (lf 7315218469) (lf 119853210615886) (lf 7315218469) (lf 7315218469)) (node (lf 16443547813) (lf 1062926485121531916) (lf 16443547813) (lf 16443547813)) (lf 3162443) (lf 1116976278524854288)))) (node (node (node (node (lf 1335443) (lf 864786790262095888) (lf 1335443) (lf 1335443)) (node (lf 7583703087) (lf 122605478772744) (lf 7583703087) (lf 7583703087)) (node (lf 7181262891) (lf 6567806583544469602324) (lf 7181262891) (lf 7181262891)) (lf 3178845)) (node (node (lf 1543675923) (lf 963853888912785432) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297241) (lf 1004396186398179364) (lf 136901614297241) (lf 136901614297241)) (node (lf 113038991888536552793096246) (lf 828755793683021866) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 105564055535632)) (node (node (lf 3959660571) (lf 864791195288076342) (lf 3959660571) (lf 3959660571)) (node (lf 58829979607051) (lf 105015306387506) (lf 58829979607051) (lf 58829979607051)) (lf 2105535) (lf 13087604848)) (node (node (lf 1351843) (lf 105559559241780) (lf 1351843) (lf 1351843)) (node (lf 68725987057693) (lf 1062939679260966920) (lf 68725987057693) (lf 68725987057693)) (lf 3326245) (lf 117660831105102))) (node (node (node (lf 11074183301) (lf 102261024309264) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376620322978) (lf 14965997576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980484325) (lf 81369766592532) (lf 16980484325) (lf 16980484325)) (lf 3441009)) (node (node (lf 10182728842672787832836) (lf 83570400542744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824091) (lf 1062954526426628132) (lf 12550824091) (lf 12550824091)) (node (lf 13872496543863466033208) (lf 909824986230177840) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 138551552344080)) (node (node (lf 10478164982626875817996) (lf 1135012670488936512) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12470512453668770955282) (lf 105015709204536) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8658034785) (lf 95668451278894)) (node (node (lf 96218610196615) (lf 864791191529979958) (lf 96218610196615) (lf 96218610196615)) (node (lf 106994141370981130044981282) (lf 129749620555784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567) (lf 119857707090010))) (node (node (node (lf 11476770955) (lf 1117012562409111568) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 122604942295052) (lf 1499191) (lf 1499191)) (node (lf 7852679251) (lf 90164517273636) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 5838921751) (lf 963862689703706652) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 1062972118746890278) (lf 532543) (lf 532543)) (node (lf 16980598971) (lf 129749620408368) (lf 16980598971) (lf 16980598971)) (lf 89620398997528)) (node (node (lf 1319063) (lf 1135043456814514296) (lf 1319063) (lf 1319063)) (node (lf 65426915254355) (lf 14966030406) (lf 65426915254355) (lf 65426915254355)) (lf 3178761) (lf 136347495333923)) (node (node (lf 102816082649227) (lf 963875879145553984) (lf 102816082649227) (lf 102816082649227)) (node (lf 1876069) (lf 6789167508031340363788) (lf 1876069) (lf 1876069)) (lf 3547567) (lf 702645106632753168))) (node (node (node (lf 1171471) (lf 819747501359153176) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 860285395295158292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13724936103172250681444) (lf 1062939679261245476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89620398407696)) (node (node (lf 48929945329673) (lf 1116978477548699676) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231119008) (lf 122607492284464) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141304224719085) (lf 97862441009202) (lf 141304224719085) (lf 141304224719085)) (lf 89620667564060)) (node (node (lf 2214830097) (lf 963865985285799982) (lf 2214830097) (lf 2214830097)) (node (lf 1549304248486510616) (lf 666609712007053320) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3408153) (lf 102265520914490)) (node (node (lf 7315267597) (lf 138546787385422) (lf 7315267597) (lf 7315267597)) (node (lf 1958119) (lf 828739303156154380) (lf 1958119) (lf 1958119)) (lf 3440975) (lf 864776894657298448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11274715152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 119854284406874) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2040039) (lf 1098955282677694476) (lf 2040039) (lf 2040039)) (lf 3277139)) (node (node (lf 5301985295) (lf 981877087944785944) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 122605479165972) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980549875) (lf 1062939679261425700) (lf 16980549875) (lf 16980549875)) (lf 11274838032)) (node (node (lf 84628054252200188107210760) (lf 1116988376374771758) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 111063492804656) (lf 1663171) (lf 1663171)) (node (lf 1056891) (lf 8707773031077955321912) (lf 1056891) (lf 1056891)) (lf 11275624500)) (node (node (lf 6509830169) (lf 1116988373153480750) (lf 6509830169) (lf 6509830169)) (node (lf 67626072694859) (lf 76970377445384) (lf 67626072694859) (lf 67626072694859)) (lf 3440925) (lf 1135014320964337722))) (node (node (node (lf 1409359877) (lf 1135002771930857488) (lf 1409359877) (lf 1409359877)) (node (lf 7583834161) (lf 122606955347976) (lf 7583834161) (lf 7583834161)) (node (lf 16040943819) (lf 828743699055116308) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 10403094675) (lf 7084369463003828371480) (lf 10403094675) (lf 10403094675)) (node (lf 864792845495894168) (lf 860288694903832612) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16577880279) (lf 1098971775351783466) (lf 16577880279) (lf 16577880279)) (lf 117658683621392)) (node (node (lf 14698127515) (lf 1116992774421282870) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173196812426) (lf 105015306551346) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023663) (lf 95668450787374)) (node (node (lf 10773348927598900822020) (lf 136347495546932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 778327) (lf 101158828245000) (lf 778327) (lf 778327)) (lf 3359023) (lf 136352529055822))) (node (node (node (lf 11208351879) (lf 981890277923356688) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 860268902083624972) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449731119) (lf 747687704002871332) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 86321931657363) (lf 9298122867041077215256) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953542813) (lf 860285396503117862) (lf 12953542813) (lf 12953542813)) (node (lf 17249018101) (lf 101159633616944) (lf 17249018101) (lf 17249018101)) (lf 89620398637080)) (node (node (lf 88521223348365) (lf 117659019378774) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698569875) (lf 14965850180) (lf 14698569875) (lf 14698569875)) (lf 17249050873) (lf 1116999921649516590)) (node (node (lf 8486322024707362447522) (lf 100063075106870) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (lf 3440955) (lf 1135026965952036954))) (node (node (node (lf 13624369291) (lf 138546787516432) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 122604942458892) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443662547) (lf 1062939679261065252) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 12282159251) (lf 783712104586002460) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1004400584847409194) (lf 1564859) (lf 1564859)) (node (lf 2072701) (lf 115454627168304) (lf 2072701) (lf 2072701)) (lf 1116999920173121560)) (node (node (lf 1269903) (lf 819750796135940142) (lf 1269903) (lf 1269903)) (node (lf 103367511432038939215052822) (lf 122609103208522) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195149) (lf 963870386754863158)) (node (node (lf 1053937981793255562) (lf 9150548936441364922432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852564517) (lf 801717702841729036) (lf 7852564517) (lf 7852564517)) (lf 3293509) (lf 837753097467133968)))) (node (node (node (node (lf 1335429) (lf 11275075600) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 136347495825504) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711983273) (lf 6567779561946705330196) (lf 16711983273) (lf 16711983273)) (lf 3424599)) (node (node (lf 26939175854093) (lf 1134999475275661336) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524816023605) (lf 122605479362580) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980549861) (lf 91264028901414) (lf 16980549861) (lf 16980549861)) (lf 10939170832)) (node (node (lf 828750302635278484) (lf 11274928180) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459221259480481796) (lf 6376063024) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1007727) (lf 9003074058645175894072) (lf 1007727) (lf 1007727)) (lf 11275624526)) (node (node (lf 10805813401) (lf 100063074762804) (lf 10805813401) (lf 10805813401)) (node (lf 999919527894007962) (lf 81367081844744) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440927) (lf 963877535526600768))) (node (node (node (lf 2483134469) (lf 7516618768) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 122607492284424) (lf 1466419) (lf 1466419)) (node (lf 15772246187) (lf 81370034864148) (lf 15772246187) (lf 15772246187)) (lf 3539297)) (node (node (lf 14161207443) (lf 9150422813661565763608) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120665752) (lf 122606552924196) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16577650871) (lf 93464394498090) (lf 16577650871) (lf 16577650871)) (lf 10939531280)) (node (node (lf 1286173) (lf 1116994973444538426) (lf 1286173) (lf 1286173)) (node (lf 15839346828) (lf 1098983324385181746) (lf 15839346828) (lf 15839346828)) (lf 1958079) (lf 95668451000366)) (node (node (lf 1026913085091496068) (lf 119854284357684) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12987084341976450695256) (lf 134148203610120) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309873) (lf 117660831187030))) (node (node (node (lf 9739988966106397196292) (lf 6443089936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987412501) (lf 1004396184787566604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1657395039200723052) (lf 765702101170208804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309943)) (node (node (lf 10537345173) (lf 9298140881439586730008) (lf 10537345173) (lf 10537345173)) (node (lf 12886425756) (lf 105014501081126) (lf 12886425756) (lf 12886425756)) (node (lf 2056315) (lf 1098979471933243440) (lf 2056315) (lf 2056315)) (lf 837759151089598488)) (node (node (lf 720662262378037388) (lf 119858042634330) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1999058) (lf 14966030404) (lf 1999058) (lf 1999058)) (lf 3162371) (lf 117660831105076)) (node (node (lf 101716168335525) (lf 102261024473146) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892515) (lf 738667309266403340) (lf 1892515) (lf 1892515)) (lf 3350935) (lf 136352529055840))) (node (node (node (lf 1140957195) (lf 7895909108658213191704) (lf 1140957195) (lf 1140957195)) (node (lf 135802102669463) (lf 1099000914021089292) (lf 135802102669463) (lf 135802102669463)) (node (lf 16846315731) (lf 8707664933691781955620) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 14429905047) (lf 85769423585308) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238511067168) (lf 122606955561002) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14020102025499227619436) (lf 134148203937840) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 783715955829489692)) (node (node (lf 1564823) (lf 837765195719196718) (lf 1564823) (lf 1564823)) (node (lf 135254830145686) (lf 122609640079442) (lf 135254830145686) (lf 135254830145686)) (lf 3490065) (lf 100066497790006)) (node (node (lf 3288686605) (lf 1116998268758130752) (lf 3288686605) (lf 3288686605)) (node (lf 1876133) (lf 945832893065068556) (lf 1876133) (lf 1876133)) (lf 3260743) (lf 981868287690473488)))) (node (node (node (node (lf 1204363) (lf 95661001654288) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 12818571352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925227) (lf 9002749779680795328532) (lf 1925227) (lf 1925227)) (lf 3342681)) (node (node (lf 10035244966473436872716) (lf 837753097467363352) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 106115288719513) (lf 860278799299035172) (lf 106115288719513) (lf 106115288719513)) (node (lf 8121147447) (lf 801731999043043366) (lf 8121147447) (lf 8121147447)) (lf 102265520603152)) (node (node (lf 101165808427158) (lf 11275206708) (lf 101165808427158) (lf 101165808427158)) (node (lf 47834057990151) (lf 134155384815664) (lf 47834057990151) (lf 47834057990151)) (node (lf 2105591) (lf 1099008059235991640) (lf 2105591) (lf 2105591)) (lf 11275624544)) (node (node (lf 303139) (lf 105558351282228) (lf 303139) (lf 303139)) (node (lf 68725987057755) (lf 90163174998024) (lf 68725987057755) (lf 68725987057755)) (lf 3195173) (lf 107215269527616))) (node (node (node (lf 4630814725) (lf 100063074762768) (lf 4630814725) (lf 4630814725)) (node (lf 102816619585683) (lf 14965833736) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389533805) (lf 801722103438393364) (lf 8389533805) (lf 8389533805)) (lf 3285391)) (node (node (lf 1220629) (lf 864774698855563288) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 105014367027236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13872528070710259515480) (lf 828760191729549360) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 136350381572112)) (node (node (lf 51129237020685) (lf 105564391342144) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 122607895101496) (lf 50033618214931) (lf 50033618214931)) (lf 8658067553) (lf 981880387217866798)) (node (node (lf 10847144907794593103878) (lf 138546787385396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 843877) (lf 1062950674377408520) (lf 843877) (lf 843877)) (lf 3424565) (lf 1117010368419266646))) (node (node (node (lf 5033517067) (lf 1117010363385823248) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 860288693293219852) (lf 64324987297813) (lf 64324987297813)) (node (lf 1657395039200722992) (lf 9002776810074652622884) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3449251)) (node (node (lf 1237015) (lf 1116976278525575192) (lf 1237015) (lf 1237015)) (node (lf 16912957596) (lf 1004418176765280294) (lf 16912957596) (lf 16912957596)) (node (lf 16980599027) (lf 129749620391984) (lf 16980599027) (lf 16980599027)) (lf 107212584894488)) (node (node (lf 221199) (lf 138549740404832) (lf 221199) (lf 221199)) (node (lf 1998996) (lf 134155384815684) (lf 1998996) (lf 1998996)) (lf 3318163) (lf 13087014964)) (node (node (lf 101166412513444) (lf 102262098362426) (lf 101166412513444) (lf 101166412513444)) (node (lf 1990851) (lf 9002749775282748817420) (lf 1990851) (lf 1990851)) (lf 3473729) (lf 136352529055856))) (node (node (node (lf 10537246859) (lf 9150287705672744402968) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 1004393986301149204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2007157) (lf 90165859614756) (lf 2007157) (lf 2007157)) (lf 3473791)) (node (node (lf 48929945346057) (lf 9150548916650155622428) (lf 48929945346057) (lf 48929945346057)) (node (lf 96718788228421268019740704) (lf 1062972119015325738) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139105067245805) (lf 828760194145517618) (lf 139105067245805) (lf 139105067245805)) (lf 981891931620196380)) (node (node (lf 8191210140627507527822) (lf 864786793483468846) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 66526963769369) (lf 134153237332056) (lf 66526963769369) (lf 66526963769369)) (lf 3293461) (lf 1135014320695902262)) (node (node (lf 7315218445) (lf 1117012562409111630) (lf 7315218445) (lf 7315218445)) (node (lf 7449927719) (lf 1098955282677366796) (lf 7449927719) (lf 7449927719)) (lf 3195211) (lf 1134990677302771728)))) (node (node (node (node (lf 1597587) (lf 963865983540641808) (lf 1597587) (lf 1597587)) (node (lf 35737416622097) (lf 105014366601224) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040960235) (lf 6789167512429386874900) (lf 16040960235) (lf 16040960235)) (lf 3277149)) (node (node (lf 3422724115) (lf 981868287690702872) (lf 3422724115) (lf 3422724115)) (node (lf 106115288604825) (lf 105014366699556) (lf 106115288604825) (lf 106115288604825)) (node (lf 16712130803) (lf 93463052156970) (lf 16712130803) (lf 16712130803)) (lf 105557613084688)) (node (node (lf 6107144219) (lf 100066833055798) (lf 6107144219) (lf 6107144219)) (node (lf 12175328513094792527882) (lf 122607492431922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056439) (lf 136350717468792)) (node (node (lf 1368227) (lf 105560632983604) (lf 1368227) (lf 1368227)) (node (lf 1567320846287716380) (lf 1062940778772611080) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3162407) (lf 10939531342))) (node (node (node (lf 1105927) (lf 102262098051088) (lf 1105927) (lf 1105927)) (node (lf 1089971177395601554) (lf 14966030344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138554371817700) (lf 1062930883168370708) (lf 138554371817700) (lf 138554371817700)) (lf 3457393)) (node (node (lf 10182836931263069331474) (lf 1116976278525296664) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16845856947) (lf 1062972118612672548) (lf 16845856947) (lf 16845856947)) (node (lf 13872528070710259286072) (lf 97862440861744) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 734172511369134104)) (node (node (lf 10478164982626875768844) (lf 11275075662) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14698602707) (lf 122607895248952) (lf 14698602707) (lf 14698602707)) (lf 8658034753) (lf 107214061568046)) (node (node (lf 127005338443943) (lf 9150449851752004452406) (lf 127005338443943) (lf 127005338443943)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (lf 3506487) (lf 1117012562409111587))) (node (node (node (lf 13624254603) (lf 7516979216) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 122604942311436) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852679219) (lf 90164651491364) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 10268893331) (lf 92369446633500) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 1098983323579875366) (lf 516155) (lf 516155)) (node (lf 16846315739) (lf 134148203790384) (lf 16846315739) (lf 16846315739)) (lf 107212585041944)) (node (node (lf 1319055) (lf 819750793317351470) (lf 1319055) (lf 1319055)) (node (lf 65426915254343) (lf 129757338239046) (lf 65426915254343) (lf 65426915254343)) (lf 3211529) (lf 136350381572148)) (node (node (lf 129205167055019) (lf 105560633098304) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852630117) (lf 765688907030675468) (lf 7852630117) (lf 7852630117)) (lf 3178821) (lf 92369177477136))) (node (node (node (lf 3154255887) (lf 837761899868667928) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 13724918087124272316468) (lf 945846087607533604) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107212584452112)) (node (node (lf 48932092846101) (lf 1116978477548830748) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 105015708942384) (lf 565315) (lf 565315)) (node (lf 17249050869) (lf 1062947375842787378) (lf 17249050869) (lf 17249050869)) (lf 1116999920441557020)) (node (node (lf 4362346525) (lf 9150566940944269787182) (lf 4362346525) (lf 4362346525)) (node (lf 1794139) (lf 738667307118723080) (lf 1794139) (lf 1794139)) (lf 3424537) (lf 107214866743354)) (node (node (lf 7315169293) (lf 136347495825486) (lf 7315169293) (lf 7315169293)) (node (lf 2023655) (lf 8707691942095406694412) (lf 2023655) (lf 2023655)) (lf 3457359) (lf 85768349646864))))))
set_option maxRecDepth 524288 in
private def p21311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1622300c62d0c01173e316861a8adf18b42b745818c5a1602003c5cf000d16762e7859c8acb173c2b246098c42182231fc6410c7d17fe32085fe8b5319042d445b78cae16da307c6570c1d192633386648c33199c30c45c58cce17122dac6670b69169633385a48b2b19c42ca45598ce21562306c6710c1917ee33885fa8b8719c42e145b98ce216e231bc6370c91187e31b861e8c2b18dc30a46138cc2184a1dec65f0779153e32f854e8c0b197c30245138cee144a337c67b0a25193e33985128c6719e428946318cea144a2cac66f0a251276327849c877b18c41de45938c660ef20acc59302b116462c881588b1f16540ac458d8b1e05622acc58d02b1001e2ac80068a9f153c00342b385be0aca15bc2df056d0ae616f82b887130e941c44365874e0d921b3c3a706cd0cce1d4833286430c0c190433d860a0cf21d8c3a307610ebe1d183ae9a7f0eac69f4da7875a369a2fbc1a10bed378e0c58d889abf15146af4d8388e6360a6a5c2ff1a95356616f8d589a7b067469e4d51860235426b1c3ab1ac506a601e81a884270bac10941ab833a06aa0f1c1a103c5079e0d081e683cb06840f2438d87560e32193c307064d26fe0d189be84ef0ba413b427b85d209ea13ec2e904f90b1617382c48397067c0e541cd833e07320f4c1a103d108ee0d1823a847f068c11f434b86120d2a1b7c3ad06dd0db61d6836c84eb0ba413a427985d209e2121c1a3048508f60d1823c8483068c12041eb834207aa1b4c3ad06d10dae1d6836a872b0eac1ca439187560e421c7c3ab071d0e4e1d583929b8b0a746e24db7834236da6f0c3f5035d35261d68d489aab068c6aa4d4d85d235322d1c19f0b45377e1f684909bbb35246a68343068209026edcc63181a03f45cb457f820a100e31382158cae15fa0e2c1c50396100c10a4dd9819e04426ebc035062537560618dd39b2e0c4a6e8c3ed082a0f2c24846118c5a18422dec6570b79373e23f83131b9b179c3254311813e0c426e5c5770c95083e298820f02ed372604580890041371e00883c50359371617484a501c609e26e1c1810c5e04ec2c5c5dd0b150ed61d183b49b830ba407182749b7f189c32ac6570ca936f620084149b77145c28f850486230bfc01a80c11b2e0c426dcc3ad09560dba2fbc307085e0f6a202c15b02ca043a11ac405080614c20cdc19b0469158e3108562838f067c20081c68b4f17dc2d34db7885e01a40f44db58a6611e4278421785d6085a0d8c19d07ea06c26d9c2131b63112c22483da9b5f218403988fc978b2f1408080fd17852f165fe80fb178936b66138ba701fa3322453c8a71b5a36bc4c68293132136be143828b134136b645388a5112a0a2444c4dab807a03526d4c53509e1369e072836c861f00c41874da582b605940884d9d833a36726d1c46706a1179e31085e69b43056c0b281169b3f0fd424845778c4215da6cec03b0361366e1f885030921366617f81371a96354c6cbc5e90af3173c2bc4d958c52364e320863f08ad364622282e3044601fc1024d8f8cca199c31d4d8d888a10dc22a4d8b8a720bca6c4c3a30a820eca6c3c2ff061f0f841874d8587de0fac63c4d159ade151c2984c7b898a132c29845b18cbe16c20d7c19d007a06ba08cc11907ce0f8c68a411998f20f7c63d4115822a057408c4d83816a0d2a131c2e104c5013e015830f009e36062af85e09aff0fbc0d64d5f85ba357a6bec02b061d35ee1f7803b035935e62e88d778ce2169a6bac6250b0b199c2c24d7388ae35c62fb85fa9adf136426b83da9adb109c22641ad833a06b20e4c19f03910bf6172854b05320bf26b5c2e505f935a61f6848b0829359e1f684c9082935960ab80969ac7137c1a283909ac31764315c62d0c55357e0c682f69abb00e405280209ab7038c0c98297022d356626a8123056d355e01e83569aab11cc05a823e9aa7093c04f80c29aa30fec02283189a9f01442cbc5970abf19842af430b85fe0c2a189c2ff0625051e0c78112828301ec0a0814702ed193616081768c6b193431a45558aaa19242404d4d895e03bc13c45f58bea197c2ef4d4b87ca00d41894d49895e03bc1b64d47818616642bac6370ae9351626184c70a61350e2c0862d0cb535060af815d042e149c13d4d3f89b60e4269ec3ef035534ee69d81fb03f22e2a69dcb7f03fa2e7269cc05d00f5168e20081d304da01240e540a7814a05dc08580d48007000c00085a2814b029c0528176835306740e781a89a6f0bac10a4d238346348a2d1c45f0469156e2ad85a28be318842f84d358a26115c33785f78ce218e22f5c65f0be915462a885ea8aa7154c2fb460781ca05da2f6c5550c0d154e2a985ec8bf300ac0148025179d084617582108aaf155c2fc459f8cbe167a699c19d036134c6314856d8c8215b2076c0e901da0082697c0eb01ce0082696c0e101be0082652c4db024e0e4217ac2dd05e926fe054823e915722ac1478281124d22ae49d82851239229e45589bf05220a1445349bf915626fc14188b891570a3c140828d11552f665f18bd903fe32925f1c1fb03f207b45f14d2b9796319c0fb8c4a9a53320c63181fd17a1349e6448c6903fa2f5a692c1ff03f62fda691c0a908d208fa690c18f1a3f038c08b4239833e0f2c11c81cc9a3b147428d8d1b808e01240bb430d85fe0c3268cc18d05e5) (ReplayFast.packedGroup 6 0xe4a119ce53073614d40be804b13b204742698a0313f6020422185cb046615a46d7809684670ea416f85c30bf615642ca82b9056e0cc41998057083a08cc1b183f90642155c24e4a03940627244fd80810886172a729c2291b5e2fcc21b832d19e1180e12082788ae30204221831b0662180c6d78571012d280e11189551c9e260a2e5c3a905be08c415b85cb0b8a056432780d701ba124c1b78a029ca3134c26889d49c9f0a546b585170a323592726c66d0279392e2c485ca9c9320c45074617886e08a429b8de30c2e19ce314850f0ce5391e314863f0cc308743304e3b807234e2709c03900f520c64188e1311fe08a44014e2f86360e4a709c53703020e7430386250c52192431f8e1310ca10dc279850f089d384e0c086070c4a1614025839d1c7627bc0398959027e02dc05c88d7053e045247ac1bb0426084429388f49acb06ec10b88f582da09ea418c53709ce359447f88031c260e5c47c82d7086e139409688f507260204221831b1061386611e823b0162358a709c18b0a6e0ecc31286290c9218fc7094d658a6e06041ce86070c4a18a42c286490ada18fc6b288651c2710dc7094d6580e63592708c44508ad38060c68e009beb0fd40d54dcf83ce078c2178e2e9ae30fbc6ce49bb87e634ca30cc6190c490bd617a813d0b1217624dcc081012d26d622180811aa526c61f781d5035d183630686230769269e0e18237004109c6138823e8b2315b42c8483188aa35c419844038a221152084c3b5080604222d6c44500fe180c2fd85710b5a18e441849a1888a01fc31186291aee15b431f88319b2220c404b499583a237824c8c4a70a612596223833088db11b42984919888e08120d8c03d036122960368e0e906307dc22a4763807a34ca3b0c62b07691d7e19f83910a3e0db23aec07f088a354a303c39d0a6e0eca24cc42503c904861d68606813319242e9406f819a031c010404d9b9205da025c831137226d4026804b059a26840c682271c2a17642b7806f00da373c04b406f809a012c16689a1137226d40c682271c2a17642eb863f0c0201ba038cdf508a9012e4dd89b9136a20c40c5804b134208ac70a85d70c7e3862037c831137226d42a089a7088602041988e1108a9012e02689190ec61d7c3b0875d058e06444ca84370452134c6f989650c2e0e5c4d8812711e2379471b8d6b114a0a544c889a7000f036416f8229031615041d184430102354c22a807100de190c31c856f0c0205642ca80990666048424d84990096001c2f983189c870ed420181069bcb145428c8393072236dc1a38dc91a6d23c603c80d3029d185e2a08de51bc5055e0398e4281eb084410b844903d101364da8831137223c4039817d0452150402689a11b9e3832026c15711e203d41cc89b109b608a430b807312320b2471b8995114a0b7c08e804c9c8b0fa44d5c037013b0c2c0d3859d0bd101360be89ab134e013404e4e43845201fc0ed80971b2239066bb85688c2f055c2a486169c7f05b40874e3d810e0cca71dc39d01e9055e4dd88f1136a055c4dc4e3989ca0e5271bc193053e35aa0abc39d106203d60c0822900e6378c07a862902ae15b404b4dfd888637f271ac21f00fe383617a8e0d012d385e22282211c2d38ce6aa82c49c2f385c718c64508a938be09683928cdb162c3364e2d8246135415c4e2b97c207fc6584e29890e1412713c15f02da0442712c0e304f5388e0f382c4991707d46454e219bca0eca6b2cd650279387e20081c89c3b0fcc0d54e05824e0e4a30bc8f11342385c2ec856f030220c44d3808100e6025a07ac1811c0902760c085410746020422180970ad215ac2b685fb0ab21614314833302720ed407a809d06c20df406085790c2d386e0c780cf029d38664dd8535086e115422189a69c0f110c70383309be7134c330844503b618e46bb85c31be60812285c64308ad116609684e50725114e22c850b08a5385e0bf8e158a860bd2709c4f30a1e1152708c31b1c1f10cc1974e0d8ade1762705c3ad067e3292704c54505e9381e18d832e9c0b378c701cd75027938062a282f51bff35841d94dfd81020cc24d5c9b9134e15040408443013215a42b685fb0c520cc41da831b06e60e3419f89aa9bf737d422b4df99b9a0c2a6fbc4db072519162ed86448afb16142be4df59bde0ed26f9c157057137c61d98def8c56190a6a0cd4108ad37b62f685e49bd7363c2794de982da045a6f3c3b11bcb13cc6eec6490c49373e04089a69b6700f46bf4d99999a32740fb8be89b1b0fac20a4d8b832635aa6bec1590c65354e04b84551a8315c43224d1987ca373a33dc3eb1b7919e603b80208cef31741f28c688ceb0e741d846738c7e11522e6c5cd0c5d19c605a84730481199e1748ddc841f0bac1074141807205020e2c19f038919961758db2809f0bfc02746618a6a363232fc2dd1b15195e17f8d7c8c8300d46cc462d82c23502310c0351aa50bde16e82f6840b0b8c10243b387460eca18cc301063109961708264837306640dc41b7833206da103c2e3040d0c7e181831e856b0b7c15a41a7832e069a30dc2dd1a310bce16e82f285e30b7417842ef85ba0bba2eec03506190cee182833a86730c1419c433187520cc22c7c5dd0b1d176e2ee85da8b9b17742e645c18bba17022d6c5dd0b5915c62ee857082b318b40ac45898c5a)) (q (ReplayFast.packedGroup 6 0x13d66ee84f49b5f152c6b54d798b8218ba6aec05d034235726a9c497051612e2694c181023e0e6470183b0827b060409e49e18516278267bc28b01b2125c1324c87990e2fa40fd8bcc990f07fc0fe8c5a985f2ffc0fc8c72880710dc2014baf9a522ebc0ff81fb17e12ebe67681f91809282e21b84f490f30e5c43c49ff89a2100a4fbc4950975278606c89c8815f02cc057817693b30dc443749d383fa321a4e8c33f06d1272629e818706ee390a4e2c1850a720a341794271824e0c8c1c940df831e037c6ec4239847209c2279c541086e13441cb84f2936b0f9418989a19b9a11f24bfc1f3153d25ee06e89fe92f3002c699497182920292102cd79040925ae0c68e08925f048c2e182b8827b047426a83990572392c09e48af87820fcc0058327065d224e040817d0c0e164669880968b1b15040c589b48ab3032406880208207164404b4091867e0db2047c11d05be05f40488139011e02542c68215020502462c38583042a1564048810290630fc424847c1842205b413e47bf885a07a23a3c13b02aa040a337c0b902f604ea334c4d109e5185e12a824f04c508ce725813a809b09345d740078466001c4f78799109a1e6c33782e7024a1d1c33482ab01be386c03689ed086e08a447885350f321e6c0c586170eba0e5c4bc89e907561f0402646698e8e19a414d893a8cd319bc426812511e219a23a3c84d0cde049447887470cd319a445c47478f321e6c3a3466993da060c29a8617072e27a427283930cd2278418d83b50102110c33cc3310bff17fc314466f89ce0b42334c7990f360dcc3a089e68ccf08c465b4603846235622e5c231056d1726054823a8b5b03bc1b742b581ca0dba136c5c10cdd001e003886110ca0b1c15a82e5108216b42e4839710ba09b46f9882484db049c47883ab0d721adc3e08dc904da05dc06f86030559172629b884109a610dc27986690c7e115422188508b5b210426982b50d721adc1728437043a2094409829f052a1fd40c38403072e217409388f10b91100e29b8e20856b1ae435b804b1ad60b1c28d8841086e0ad4201839710ba049c6f988f11bca2092201c84109a614dc35b804b19e213cc66585cb0cd630bc31580cf0fea061c14183b110720dcc3338856856b0b1c42084d3086e35ac29b86b90d6e087441288131c9e20e411882b50b86198c279839712fe217215ac8410d721adc6ac82b710ba046c5054007856a19e42d68007058e100a3a2cdc9042d100e2d68535086e255411489d904fe0b94025829f052a234c4e4823101b2100c5048e1919861efc09387448f7f27644c181db0932326a3a2c8f10f9e1f342e4c7c10c05100e11489d91ab2171c2e485bd0c7e100c1314007872e0b1c21b8229031614d417284e700961efc1d581271ac623c43e082410f86001c14b829f1c362714036807701be1d7401081770116241a003c1271ac608a43e0824111e20b940258007055a1d144838df3125d1d163e1871f04d9001e3e184370452062c29a82e509ce0a544e28603000e22bc4b889a1076a0dcc4e9874190620cfc28f8390800f10dc11484d31be61d043a2889312d6001c4bd49c587aa0f1c3b98783087e23361188cc28f870c24183838e8f7f10dc72887bf053e25423dfc9d50f7e1f0c4668951052a271400389f684db372413647c1824e032c1a3814f06560e3a136c3ab02ee34bc13685710a42085a301c3ab1b9205dc3018521089215c401081e900920842301cd37042e36dc0de838f067e03c22d6c679058e16b43e687cf13b208a46f989830c06234c3a3c0cf13a1180e16389551c9e27640258747139116b66b58515058e14d40c58397045216b43018cf70f82049c1c9832b1c351f0606787c50f82274606f81128c0708a46f982c71ad6180c4a889070e3e1c844bf45ad845214543c1878513aa049c1c988f113a20c6c6f2808108860cc42d689708c070b1c6b5804b1be6180c3a389c512d61dd43b9897f824e282a3a3c283046232dc11d823d1aaa032c23483548c0735ac28a8517058e393c3a1874712fe049c6b18571072223c469783470c0533de37286e7115e23346f981271126282e4788de49407088c70846798c2e19e429a82c713b208a421b84d309e6198c2e18a03052a2552501c9d9009627241188d591982386450446798a6a012c16389d9045210dc2698ccb19e213cc3318d770b9630bc06788d3050627244aa8e4f1306076c6c845cb84aa091c6798cc108d2366a15ac2b511ae1f543eb80df019e044c14f895881bf059407080df1c3623c433c42b5941e062c29b87d70faa012c15a83971416049c47885cb0a3e14542728d6b13b609fc4188a0501b60dcc1da86270b7a256414a89cb046227fe24d826290630cfc1c7836d064a03b22e5c12703160e4c1c889ff06360cd419f8081140a036c1b983b50c4e188c30785fb06ca144419842b5941e20c46b582c712b20a5402589db139608c4269818b0a6e172c66083b30c4618942e18649056a07c42794831941e146c17d87d5058e20c43338a0506e633ac10d89591c9e261a418c9db0096272c141823119ee172e6aa857d847a11a41a74233906223f441888611062392411989ec8ae30c94095c12b0725155e00a80d4893b15f409c43f98a6a05f421b836380e6354a119c17d1ca60e6c50482330452139409689fb0ae2) (q (ReplayFast.packedGroup 6 0x7d453c4ab3849607d45724aa785ce0ba417280c3018204bc0798ab2950b0b542be8b1d14b62a142928aed154e07d45a84ab385a6122c1554aa7813e092c5518b5508be2a6a551c2e705ca397a54dc03307ce069c17382e50b3616642bb8637018639ac2404a93849a092c5494a818146118419e4a71959618ca524c52515d9290e07e8052946b0fa432ec0370625176e2ed865c945b14fc17b42d58afa2a8c5558a4905ce0b9416a81ad14e10b56524809f145a192c51a8ac108be093c16a4a3585ce0b9429282d11536140c55e81f1153d28b601a82e705ca15dc2f38a2d15820b442818d87157928b617382e50c4204bc16742d587ca00d417382e50902139c51682d494630c4c6c08052945b04bc6ea457d949a0b9c174857c8b2f01042cb4a1f80823a6250dc2e705d239f24bbc2e705d217223b0c04100a5195e02a83810641159e10d822512ed071e2b3855f00a1043e08782e905d6071c0e8840103a6073401f8a2d0cae287c5538a710ec203ec5598e9f00a615842ba80c08caf28b408782e905d6071c0e98a1b0cae0fa45818ac5021d286e7428a1b1502092c58c4a1b84a23a8232bc2e9021e0bac0e381d1145a286c32b81a6943700cc3b08a1a8caf28b42cd85e70cae286c01983131469195e2cd85e70cae043c5168a3105d20bac0e381d31d2a2cca518c2e905d610040e6803f1d162a12516c2e9021e0bac0e381d303a228b474d83e7148628d45188ea504a60272521ce9b005228b41f3810f15d2094c0d3859b0bce195c5214ae99d360ba408782eb038e074c5748afe9d3728b408782e905d610040e68013007e071c0e88aab143e0f9475283130bd215940288e9b1d2f05347094a2d945a043c17482eb038e07445558a43958a2c0a516c10f05d20bac0e381d303a23a9475183e91d2e28c45218d23145a091404e4e979d460fa4174810f05d6071c0e88ea50802073401f83130bd215942ce8053034e3a1474b8101048a2c9a751c2e9021e0bac0e381d11d4a10040e6803f143e3a8c74d8e4900a13a8e174810f05d6071c20081cd002a00240e9814d1d453a9601b802b143d3a8e0b78161022e0352562c1ed158a2bb2750c2451d0a29f274fc2471d0a2a8a559c09f01422a8c5268ab29d3b094c0d34e9b953e02545244e9980560c4c6c080509d2f0ba417581c703a62bfc0e88aa715d307b45628ae89d2b0ba417581c703a628c40e88aa7006e0fa420081cd007e2a0474a859b034e092c7428b189d2b158c02980fd16793a4e2b28052958b0b9c17482eb03ca2b140f14e9181b627dc747cd430209398e73189089d1b010c0294e8b806603ec2cb4e8987a21242743c04301f6014a742c2e705d20bac11e823b079600540e64e83885e01a40f54e818c2218ca0d7c1cf035d1d86014802714e116fe3b085be9cff17b42f74adf87ce2b3e12681a690a70dd41bb885290af215c3fa837310c12b2e1d4808702b12b1e3f282890fd12b161e4801303992a5e080805294eb015c20e83208b0316fc2c08104949b0b9c17480b508e6090a511c9ef051626f2292c2e705d639ca153c2e705d612620d6c14d059d043e5678adf054e2a5c73f810f0a4a14746ce83f50a09043e53a82a7152e06b40878ac703aa2b2a087ca4d158a043c04a8a22821f3a045658a7502de0584511810f01f61f8a740c2a7152e07540d64e7f85ce0b941684ac785ce0ba41238255158d39ee0b08169029d2b7e1538e7b152d2b1e56f8ac71cfb11a411e4e7b9cf239d6173816102d20b9473a4e7987e6367273bc63715b7117c2404acf959e0b9c1538a97007a149428e82e51a660fcc28282d0959f0a9c0d88a96854f0a9c5638acf049a2b7c1258a7505ce0b9416782d1029a140c56d4acf959e288c01483e9013939d60a782ce9ce701740f14e7180860c62737c46101460cea736c413114d0a9e17382e905ca08f411d85c908d2026c53a8adf04ae00cc1f381a70b3616642bb863701820a9c07984b30556229c56549038c6e16620d6c1ad05d20bac172891d120608645624adb95b607fc5264e6b89ce04bc1694e678aea16640d34e6188be11fa72fc50305a10a9e17382e9047a116c234847f15bd06b617482e702c20b9473382a702de04442e48ac71cbe288c2648adf08be398454b83e7005212cc0d681a71cd3166431b847e9ccf2b2c0d682e51cc639960b78161022d398e43d8287121939866d98e6105d20b94153816f02c20442730c1ad1b6629d40b781611596288c08780fb10f5397e0d682e905ca012c1548acb1cbb0a2448641ad835a2b1c17382e905ca397454b8245049609345658a7515be0a9c15480cf09160b4a72ec1ad158e0ba41728e5d15be093c1248a75159606bc20682a89cbb06b4563816f02c20ba41728de114ea091c5658e5b82220a9a0d6c2e705d208f411d85c9078611a40068a75035a2b7c12b8a969bcb0dd46f24e5985be134c2ca4e578b72174272ac543031208ac70644718342067c109446d88e211b2729c487091e36c24b2c08712c919e60c580810cf20ed22cbc0530b2e069a728c0411c9700ac0298e499b020c32721c12d09ca0e42710c5470916133270cc11d09a60ada708c4ad04f9382629b83970765347628c8d1d042d26e60c589b89b5f0a846d74e03858e03d26f2c0db092a0d926ecc5c50c9d373644784371115) (ReplayFast.packedGroup 6 0x8a41ee4c51920a287e1138229109920760f88c4c809f287c1e083bf0a32149c027881d1ad605746288ec107de2f241058ecb03ce0aec00982790399261e4c3821b10c920a678288290fc60a143f2482985160a444144f059072012c14187f498a3207428c8d6b03260fbc69d8c511e0a3b3c4454f0584521f7c767c101175d31f6409822912b131e64458c5592b20a4448b4c01980207f46874c51990e31ca027ca1f103a10440274bd58ff61f8405c881687bb0f74025898f0516228a1eec3dd05220a1445443dd93960a0c46b404f8a3235ac0c8815d0a4e35ec1f6836f009e01747098356809f10341f683dd1e0a31e46288c4900863154114881310a6013a40ec4111011086610c82270452087440e40498092072a5e4cbc917a931e67678c7898a331440f88c7c9da7262410d88669a733abc1638d38920b219411289ee900b2414114821d10092026769822710113b3e0f88c4e9b0b04b41624a1f87de10441f68a1f081a31564ac852712a631541bb837111160ad44a34c55990632147568c8109da256a50fc2290822103440983ed0a4214644078c55143e10dc282881498ab149c2d18ecf06de20341b88c49990607c46294a1f87ba36145ce8a1f18912f5662a81ef17a93b9e0448ee69e0b2e74781c1f117292f260fe81f11791395e29f81851cad277e11289eb13be27bc0c580810a7a0ccc2ff83b481eb059c07a8210800f001c50a4f01825a049c16b49059022086c4824eff8fe6086c4484efd905e086c4b142bd857a090277dc99f1def08944174567830e3bda10cc567109608644114ef786ee125c06c853d1ded3b4e76988109df30cfc1a74ef7876a189c779c2150b7a19547794ef590521f8c416804b092e15041bb8187170d3bce7618105049e12ea778c3771d0d3bbe1188ec29ddb14f40c383770769021600480849dd70aec7574edd80723b722f8c5a10be2354272bccf71cae0bca07ac2c100ca03d2774c2c103d13b9e02e82109dcb0cd43064ee3817215fe2bf83b49dc30b241204edf812a3a6276ec14d01aa005c03d4edb8172023a5c3cb8707693b660dd8a569daf125c25f4ed5892e09b2769c22512713b46314863f089d3b3e1e083bf04160724766c01303cd3b2e10581e4901308a44044e9186ea3a42084c1870211269e0d189a68ebb088c3ae4e0d83123832764c427064d0cde1ef833693ff0e5c4ff4239809208e2505c5351415385e2a18e169c6b062471a4eb787fa3ada36dc1810db518361b8860c9a3b00c41894acb85c62b2a0e0c08b1a3903ae07581c094af038c52b402f806e00ba303c1810c0d0c3e17f830e8c37151430d4ca587563292092c2d105b204941624ec787ca0c4a2d6c4af0b593b161fe83ff0a613b0e24b82629d830fbc0eb4ebf80ba016469b4ebd867e3aee09383909d7305940ae814e9d6f107c1f583da8383070413d4d47813e351a75ac46d04811b6e1cc83b08db31b6436d83da96d70dc45b547cd8f6a0dcc3e6425b8462096a17ac1810a8a0bd2759c4370a6a1152758c08108860cca757c05d03d13ab628c85210a0921e62a588789547110c5514eab830204ea754c18b1c112dae29e89f695f32dac5958af89d4f117c0cd460d8a7a061c3068de49d4b095c1278aa49d470d6c7374ea18a4605ac1628e9f829a38ea74dc46706953a5623484909a8f00cc6a381a69d170fc46cd850307a210fa743c53d1a513a1600b800d00f5240e1c088c08c6b009c74345739206069a2afc55f0ae5178e01980c08873178c31a8438935301740f345978052165a44ec89d1352228244ec37106ee227273ec3ab00be0c9a530ca4f16562982733c5511aa1397e11f82c496d32da41c08b7095ef0404728433789da11f20e3c1ff03e62bda09ac42503d1024e19b83170a9d01d609a8093038e01d26bec385070635f26f6c3ad07562a126ecc1f91621372e212843e9b270e045404d83815209026c0c30d1bda2a02572c5ed15c927ce1bb89f2970f36fc25f45558aaa17925aac57501812cce1e8834a965f139c2484b2b87562c76034842f064d2c660548ae988d209022bac57515cb17941864305805a02841828613061d0216009807a8107020c042854e956708ac5594ac59cf2053a560c3f51b392af615d82d092330eb41d58a7c91ab0aec16748cf94da06c428248c99b961202438c87111aa23241ce88ce91ab0e641cd88d4810f021c48c46139b2e02f22f0c6130bc10816043844704092ace2a1844303122a9e54982f6954715046ca8de2953713546ec86029527364c2eb465f831a151426883970cbe2a4604c84f0950b02ac1a549a986ea26a253ec3091b0529e612b81a694db0fcc3b1400387ca191c32585b10bce000c189487983260a8c6b5487190e221e44394a57853609ea529c85310ad06de02281b6948f07cc5d14609857636da2d9c6090b65166e15d8267047515f626d838c8aef015420c831e805f00bc0148b8685ab37b4189409d950a0b542be809d0aee29f4722457787d200dc17382e50aee14947228e5f14f115de5298a4714ae027c12581a70b3615dc06080ff14c9027616a8a8507d200dc2be809d14a6291c04f824b152229b47338aa69523117c125809f1535027616a8a8507d200dc2be8a911546027453eca9314fa095c5974a918a4a391453cca791522092c5954a799566)))) (q (q (ReplayFast.packedGroup 6 0x3c942df857f0082189c31180270b7a0d942fd80511d8617c4199855d013e020a0a8c5410452085418e827f0d22149c19e815106e23cbc3f641518fca125c17087eb04fe0e8c290844102a21fb41b285fd0c4e18c41da83af02a6060419887dd06360e0c1668c390fdd05463f284970fd61f8c13f82030a421104293835902a23cac23b84790fee0d04164847506da03a411d41518cb618ac1da815302a2099219ec2291dea315c2b38433086e38a441d4215863a393c628831d0d22393c0dd827f08820c5478980ef8a7a061c1bb80ef1096186c2ea82150c1e19546da885501b637944fb8f0f020903be1bb81870a7a149c1128f250c4e195407789e501b618344fb8f0f0afd0c5629e845b044e08a43f4869b108620ac34f818706ee3c9431386230c1e19542fd8db5062a211218ec2ad04fe0c5c445827f062e201c63e86911b6a20441bb853d10123d4408489470c4e237c24a8655059a12ec23c8814862f201c63e853d0d22116c2208229101638bc3418687030e0ddc79286270c46183c32a85fb1b6a203418ac49501b61834284836713ee27242bf80a10aba0c5418b847b004e181404183bd0a9e0cf418e83308d233d5c02785191eb63d746d88f5f0d223d8c114877105161b8a7b1c695051619fa7afc7d704521ae2348c6910ee21b8c2b3875a8d2308a434a867f0ace1a427aec1a1033e08440af8f5f1ec235ac13f8f5c9ec33d8435982250f293d8611382290d393d7e3ea82290d6d3d767ae87590ede159c3704f5d84521a3c34985670cf93d6e2938e4f0f8236c47accf590f2e089435a4f59844e08a43504f57809e3d647ab88090a3206840cf821102be0ab46b54f598a4e1f047abcdb11eab1a24114871c8f8306840cf81a30f811fe63fc88de902b256c11488149ea7067c0ce81d69ea3062c1da444d87960f442264e8f81b2125c7474f4f851a012a7a5c1871e4a36fc7a54f4d86ca17c27a5c3770a7a3b5a7a3c5331e8d3d260b28d3e9e8f06042864e298a4214647144f45807203527a1c41f087d3c3e19a84771e1d3d060cf81a304ed32d621489a8876305ec1d886270c4a08542c28cb5020914361ce84790a1a0ec279fc3fd082908ce70c811d04653cee1458567102d099632d86510c0216e419985f104c903be0778f3b1a913cf61a28eba86cb19541b2847713ed3cee239827c9dc703640c382831dc53ce61a0836c9e6f0c241b44485890a0f6a79ac1a3061211cc1ed4e4f852a393c799c1bb0c593cc61448ed686cb126c06e85210a4e183c2de83649b4f093c6364509830e3c94313860f042a0ddc24a80db06ce27240828317004e0142076c0ed06dd0d961b2897b066a08bc23a44c18682369a25ec4c10a1212f2225c44b009e1052797c34106d136d61a08d48811b02340bb450d8c4e189432a8649097614346da4c4980c2079a5f1cbe3189119b6268811f09e219b409d4f1b88f23c6a5f1c1ed03f632c25d1c1ed17452f265f18bc89d1f3a3c25d4f2d85760792795c27f052a12ec24b87e49e530e9454d4f27817204fa084c2910a7a0ddc0844f2586ee3c8e29e83b49e4300540464e5981de09f2717c2290fbd370e06e836489eb0e7427a8606941711e4505426d892e0b8422082c7059a275c508823109a614cc1368ec2800f0b340c8800691e70ddc29e8567021223ca681c441058e0b3441e886309a6396423c8d028b0f125c29d811f153620f416488630736161c09d4c578882315a084c187076a18942c280b90afe04240aa809502712a6e1708a9a9a53370c1d94c5786ee350a40bc21d0452205a4a0c521088220444a989591282237c039853d06ee34a433c8e2f129d2f5e62b81ef17ad202e114880a9e3f08a4407494986e62522777cf1d043625a4777896e9e3b20dc41f8eef81b23bba78dc4ef0a1a12ea78ccf19179a07b45ee4f1983f207bc6264f1790be086c4c04f159002086c4734bcf83de2f3a412c21d0452209240cc21d04522062410c229043a20822f8c5f1036d3c4e3f98225116d3c4614982871395350e0c38d429e1f02dc1aa4f0d81b23b0a785c837044a26f26ffc5451bfe186a783c9ef116e27ac29e8f06893b02e424e4f09892a0d9a783c1870b7d3c162a083b49dd715041d7449d82f612740824ecb984607b460b45bf99ee0ddc2df404f87d6013a6eec0f502ed029605280f09a87150476883b4820f0ddc29e81071a8612ea6bac0ef04f5013e208804e836f0fec0db42bd81620af261ccf010725161e23c85350b0e162432a866b1b6a2fee28684b8809f013c61c8bfa8e8f05f41ce8607027e189c3128095042a16143a34cb582aa04ea5fdc3ed100e07ec5f181f9196a0aec604824d17f532d61e183c103f62f8c0fc81e91812005c126824117f5201e4038916987320240278519196a35ac0c983c107da3b746ba8edd1872201a65ac04f07da32d2681c66309dd282e1ce86071bba282a65ac80510120be468183c1196a35d661c89169a0714bc2968edd029a340a65ac80905f22014297852d1d9632d476e8d039c26042c044805b02ed32d640383c1187307ec0f68c3904ae092c65a8eeb1a0530e66218c21049a3abc15d8c38827f0e743038d75027d3b2e403880907820b1c0a68eaf03f607b461082571969281632884b8900f08a440347f984521fe2414ca0f11ae0dcc50243dd9052) (ReplayFast.packedGroup 6 0x14f429f89ea889722a414488b687633c4451143958ce20d42076cf3701d9023e234808e86cf047c08e89d486cb123c756434987c23a6202dc4691b3d016602d805902ed001e003844b06910d4e297852d041608346ee4349800e2012041c52f0a5a020c624864c867b2e8c5ce43338852079a18bc23112f5054e0328176800f013c28c80071c6e3d8410c8f591b62149c76c8153044a089c432883704da0c5c1b884c110a90c5e1448227067a09b20a9c04f0a32001c71b8f6104323d646d885271db20ccc1148a1f108620cc424882b02a60dc418b4153850a125c17083a90a7a08a4290844106920d942fe86270c623c14775815303020cc43fe831b0706381442343498452149c18b4333809e14640038e371ec208647ac8db10a4e3b644f789eb1e163bec425834906e20cca1a4c2850a7a3d44313836506650cf630d85d50caa151479843338a4e1e5c4f284c11b610c7668b825319050c5e260884485670ddc7a3415186a20d5c2338490820f0c241a7408f9e6a0d4a028c2911219001e0288007043608743f94007800e01443f082291121014600380510432261c083808f043601440038f1706ee14f4166880102f6201428c85271dfa0a4405c83b10732054442d82951ad6056c0ae82c91a7e19c413c4107820e01440038f16820f041c0478051000e14f41d1821b05c614642208efd1002219c402829103220b1c6b5883f052a134c7778ed5106d041e083808e84cb390c6e78e32820f086c028800706ee14f40c388671dfa0a44286408f800e023c0288980811f023c1668007020e01444734107800e01440834109981607c460a4107904604244b1408f80a2001c04782911df9023e02880070882023c083898111ce26244b483a3030e14f41bb82c705c2125c4b784d31dfa11ec318408f8a32023c083c98113120ddc7a38efc811f239c4028191052a35aa028c00700a1020e21481e480a3209441080830452087410c8051059a1fec1bb8187100a14642938f3b1e0a206431382950b6e35ac0ae82c904f2206c40b822f0172041c0f6825881070a4440b4051843a08a441382190a321104028827f010635ac0c887fa80a30874114882706ee061c29d8f0500a2205a003c265011e001c136c9eb044a217a132c08f044e08a40038848811f0994047800711a109960478007020b08a43f8408f800e023c5078229011e001c430408f800e041404789f9075209944e38e4f12a5099628c89b3032235ac13f80d904d9023e0478105000e26ca047c105000e0acc727808f04c90c560fd81f9178d023e14888fb13f2217c4e380b90752036404782c913ad09961598105000e393c1488203088223ec4fc8a1110be271c0bd80b90a6611e4040849701b23a441328d52856704140038952845b305c0fd8c42842b0d1472141058452001c08286af0459041610a8e4f0452001c08282cd0a76213c41a882d10c60ea424b84371a05041610a8e4f07ba001c29d82290882149c4278835105a1ffc1d4817b01720414429834106da05942c38d6310b1041606c8497020a3a3c2bd84790b72218c13182c9046220f2116c229000e013c3588db0842b001c78f41078302047478285cd056503be6438c2e817707ec0f68c20810710dc2a08ed10c0d014631286490c4e195421b8f1a800f14640038051010624144ac8d6b1c9e064447f886500e6235c4e580d9031624141d183dd009602e4793808f020d020e02880070d22148428c84410a4e14f404180bb0fe622a445e8225092e22dc6b5815b02ba064443a807301de3d4433c8e870c4e0c6c465860f072a0cd41a48dc3118903be1b88f39118902ee04180510d2203bc785828b0176212c77d828b06ee061c29e847b0baa186a077c377030e020c29e8051000e1a4428c8d6b032203bc400882f02a320dc14580b90a123a3a077c52707ba3d2c18e408380a2001c34880830fe608944458e4f116d020e041880903763bec14880ee810714646b58e4f02b606444a04051800e1a4429085190a4e08a40288a1f18fa35ac727815d0fea20e402581511e72215a028c229044e001c34885210a32110402880830fd21f946b5815b03221f743f184970a820e8c50587f705921f9c54d87ef068a0e42041c05107ba014419e869080a308a411380511c5e393c3f440518452089c348844100a20c54148882a80a3393c4038291062d001e1d1827f042a020c028890510ca272c46b80d90096001c47f80b9011e1d1c083c9db05922852003c2ed000d014610a8051055502ee29e8203088208940c588b71e0e3c941bb86271e9a277a028c53d0106085413f869104060bb419987f3106e20bc116818706ee125c06c85af0ac612ec42a85091d1e2dac08380bb0cb60144308804306cd142641b80d908f2219c16682c910023c7405c858089770d041a7835108ee02dc747447b81b2125c77943338106085413f86910a4e0ccc45484bb06e211ea25dc53d0a4e3d44313836508f73cbc462433386ee062c29e827f0a4e3c9431386551dae0c760c58f250c4e19544c788f3059a273423c8b6b1e5e270a041c21504fe1a4429085270452020c50f87f510723bd40a88f2f10ad05460c385411dc60ed44018625059a192443484f31e7a2172041c5410452089c10a827f0d22080c22081510fd220cc34d88430d3e061c1bb80d913c2)) (q (ReplayFast.packedGroup 6 0x9e40ae82fc827704740c0853d06e21b6c31386230c4a19542e185851ab204ec123824f13ed2d9623c89cc8b6304742d84b5d852e37025acc18116a30e6469441eb885a0b0c0f54b4196821c6a48ec28d050624725a7c3f1087d108620f84210a61023602c808c96831c2c1158684967f3104609824d186d2cf66d883db084a34da593c4f706ad2c4627e835696070f047444ab78f7e0bec29840b5816a3522411c2511c891226241848907b50d0e1a18ab6903f207c4114af3829a3d1255bc4a306d92a2e0278f4294cb109409a81e500c2085a50bc0351ba906b608f81ac92ef06041cc83b28c33109475745b189aa06b22bbc18b1e4502fe6e980be89d712bc72c43f7998a092c61942db82023a3214ec041152d06d6252829c835b06041cc8d890c320e2206dcda30921024e51f81ad00da39d40498b7314da036a0d6c09316e6036c73c8a6481b7036c53280c10139036e0498b73054e2bcc0f98ab681830b9c17281ac8127036c0498b7701822b0455b40c1818207d457940db81822c4457940c185d60b9c74185251c1d024e1f082ff05ce0ba41758b0315e63a0c5b284190a4a2994018830f00aa177c2f485e50bd615e431b83210aee25dc5458093049e2c9c11e83d11e59024e3028419021e066450b82db036a2c9c5268b6d08ba028419d86e3070e024c1de847f0182125406d84eb07ee3a020dac5b10332117c04f83bd0a9e06d47534977821e06644bb8b2708be0ef41fd8b58960707d455b8b031b3a2c460fb8a6496070f041f78ab705ce0bac0fa81e515e5235e46b82290fe926461d6899095db0cfc7214ac784561712410c43710412b161d888d68b1f0b8406c858e9577020472a4aab843601fc04b4a91849e31a2547c8631b19054e0f1806102a5066e11184450a8236544a0415782fa055a051c0a3033529a6204840f07b50296052817687930f241e0841494b70f341e2841494930f3c1e38414947f28fc5a88b0303fa07c45248a5a94a7005c00580d4947f2c0c1538aed03da2aac0b4c2e702c205a41728a6d158a0b3a502c0310619258e5a78a3f00560c342f4856512c62aec51f83ef03561d8c5478a0512c62aec0ea805301f62d02523c3ef0ec528160218b5c92c728141968962940b3764534496396f207ec58840c58a72089c21b89630189171e3f287e704621f8a0aac2850462125c269853308f228142dc85c302a916de2db85c6929325046b08948944705746b54a1f89460da2242c48d0909282e0c7811094033934278446588ca119c75d49f98bb612e24f7c3a307520e9c77c89f093d70c8c1c649e5825a38e226fc4df09c60f6a230c3ff094e0f6a0cdc4610335278e20c832093c334f41f7876303aa04524efc18d1bfd275617484a50a6127365eb81f903da2f924e4cd1b03991efe16187be938711b411e446f842634dc04581ca88d711bc23585309313075469e49818802072a4bec46508c614c24bdc4dd05890d8e0be83628197032c0698dc892e72cfc59e81768943128424f83da92c7143c277429d853a38924a4c22b05ed036e06d83751e1124162038904928315047a84905881a35ba479c5470a09144629d8f510c4e18a432a863f096e144422b48e789460dba464c3e50c42117c46448df9b4a053a462c1890b8922f6183832e91230d5c74d835090d310fc197486790ce267c114882a90cf089c77b4863877e0f2421f485f8a722a444e242f1884210fa062c5431c620bc205fc0c5000202fa42dc3eb0792108463d84148473009c18940ad815a08e242bc21d1be520a65e488288c6310cc31845818306160242ac4a71e7111ee29d847a90a70a2c786484d894e3cba425c4471c79211e0158ec6908b136c7024843895e35d2138c4e304e120ee1d28d7c80eb009403a40938602024a3a0c7c30e8118363068f048f5b07fc62646dd8dba1f3437246dd90761b741ba87ac90770ddc1b886d8905334ac4008bd903e62fd2411c955128a0dd444447fd9cce177a343c6870ff917562ea89ec904315046f88454903f207c44683711109207e1bb89488c8b191417b48118a823b441d9480d831a37ea405cc7317fe07cc65548019a5607d45ec469b90021a6a343c68718a607dc5e8480183ee07fc5ca47fd996230140f98c828c8b191422847fb8dc21ec41b987c88e271b0438983730e2d19de33b83e707d233623f5c1f518351d1e65181f519d91b8e22e84808d3f2eb45cb81f517411a6e5c081f516fd1a465c58a4717391a1e0fa8e2a8d07082c1994679982603ec63846758052353c0d3464f9a5a045a326c04300823242318c3e10231184664f81f518b9183e62f81f5194118362a08d948bfb047c1cc8eaa85ef150c17b45d593c60dd445a45cd9dd637bc22940718a8201c21dac18d0a8a0ed46b0896a88a3150c22845c58a8611442dfc6451c2916de2db825a856f05940b6806b1a5905567618155056d16be118864f0b8a38620dcc0450371161e29983770ce90ace14882b28b0306140bd87fc8aff14f424a8371170d15ee2bd8ac705260a2c419457b909a1fd41438838843f087c2bd881e843f15fc111821f13c915fe4b9822b12f915ee422822110a9158e0798a528a5f02ac1a7450d8ce22c641a8450981aa0d5a260c4671b3d0bce29f82f2897720a426084bb11a113061bb8375140112ee1b888c488f7) (q (ReplayFast.packedGroup 6 0x129413d42f3805628c200dc3a9003504ee114845480e30e6409d4011802201c215ccc0b183a093461141239e32048a119cc9d18b607d4666417f81aa0d52091cc9d18b607cc5f44107887e20a200fce451a25006e2238a708023007c008830900362db41a880b701aa006c386879300362db438683091a920d3c1658477020e0b3445341078612006c1b58f3701ae124c3868d49020e1dd402587850462048c1314107820e0c2400d836b16da035c6a483770d9a1b240bf86d0820f0c2400d836b01ae2db43868d49003e004436f87cf0eda0a2c1a7835108ee02dc08387d301aa1d5c165877f02ff08c476181238b7616d412d41078612006c386834f07ae0f14597401b820e1f2c083801b02fe2dac3e987570d1a048c37d8233074e0f5c00f83070612195c29a82b913ca0e343bf8241099e37143b6849b0b5d0ae6083817f16d61f4c29a865702461bec184834f08ee1a3411983a70cfe1eec08f84d11b5219ac33185cf06ba16520bfc1070eae08cc15c8495020e0e9c091801b07ae0f14184834f08ee124437d857d0f761f2c3a9865706921a840bf828f13f20bca1a4cd5b0eda0b2454d877e85731f3c083c2330246006c1eb83c506120dc408386ff069e0d4405b84910afa1f1408f82b90a8a2d6215cc6a10a9238dc39041078246041c20986ec820f041c184834f08ee0d4405b813f0732047c75585850c4a2dac0c08d890fb504fe1cc81810a6e19b2083c01b020e04fc2a28348827f122c23b801b06120d4405b813f05720e742098724827f060418387c7027e229427a42b9816e11dc183830913ca1f0c1c68b190236133c6e28eab0b0616242e1866b09e21d943c385cb0eed08ce091801b060e0c2437a834f06a211dc05b874f0f5e060415c848b0f720e7429b866d0f5627943bd8b190466371411887688573048c37a87af03020c241a880b7069e0f5c1e287b7092214f42be87ab023e2d42091c01b0612033c1a8401b879a1ebc36a837513ee0c243dd834f06a20ebc23b848b00361a843e9873b09a20b1c0a6877f03b6048c15c85c30cc618b43dd87d309a20c1c70784ee875f1b7c3ab828d0d621f2c55983ae879b0f341b986a508261b0a1e6c309069e11dc1eb83c507a60f3436c83770f6e1b5424589f70f721d3c3d583970a6e134432a801b0d421cd416384f10ef6198c0ed892e86eb1b7c1ba87ce8d4b0dc41b986e6875f1e841d786d68bc31784186468d85ba0b8c00d873a8d13150c11084568caf110c3d046338a82110c319862b12ed19561eb83c507a60f3436c87ab0f72134442f462d8a6a1f2a2fac5f518c517ee5f1874718c517d62fa8be103f2328a2fac1ed03e62fc216ac03707d20b546c9456d8a0610fa288c4a504ed12de2cf81b8883b0f941ef8d12870f37e423f434990f21a82144c1d1039501c6344841306121d4c03887cb0d6a1f5c7a8818b0c4e19541448f310ee235243d9857f051e1d6a144c6b508261d4c3d287cb1ea218a42b686230bf635dc00d873f12ca086c1848bab19a6339c4dc80870056107467586570bea0c32038c68908261d4c37b838700e2006c34687310d5a1cea038c6890dee336c5d5804319a6104c3a984b705121a9435883490886063403844b78f4e1f3c221880c85130e1c34486f719b62eac0218cd30a221e8425b8289156514460c4802b1292144414983e5146112de3d0873b0eda2acc0dd827f052618b468f86de870f1a2437b8cdb1756010c66984130ea6111422b863d0caa0e1c35c8e990d520f9425b4387888a115c31c8d77060e33841848ce7161e2c340cd8d910f9e076c3bf89e50f760e1c69a8493092a3cdc3d746f78dee08a410e868c8d53124c24a8f370d511bde113801a8d131c64344871d0e2215040c58f050336110c31487050c7e006c11584568d7b147c28a84cc8d5b25042218d9483730fec0dc469983fa1a560368389886620021aec35d071119fe37b878b0e01113e2218810880706446d743af86ee0dcc3d3870d0f39006e350801b0d6a0ebc35888790cfe061c36a89f7059a0b1c35686bd0d3213541cb8402875f1a9435a844307520c1c35c853b14b6393c34a871505c2125c2ca86230c721ac4776844f0cfe10cc5b6829f1c6e045419786a91b4215240a683710f861af437b83ae8e2b0c1c18484cf071a1ab426a84d10d320b2435e401b8d42006c16687148ea71d4c3e785410fad1d4e29d853d0f951c5638a81911b5e0c241eb83c509220d541e283d3060e1d4a38ac9f7078a0f4c21f830706121c7439287151eaa10dc6718ce9070233c23c9c3d7078a0c24248834e8ea70534434401b8d421d4c00d801100f51e2e3c587d28dab007c00883090da91d4e3a988bd078a0f4c21f478b87321f1a3a9c78b117a371c2be83d7003e140c77087530dd91e3e6608cf3049a31923a9c0731eaa0c1c1848bf717ce2fb45f98bef17960e0412687528f170c1c197801f078a0f4c008843f0a9238dc06a83090a060d5237bc6f707360e743dd46f78df60e5c37b470d89463cda36ac0d506a11a863cb86a104521e5c3c586a10e1a104c3c985410316110c3cd86d516da1e3c1b88dfa96db0c24072836a8dab1e6c3c9854108861b546ca8eec96d7122c083457d860e0c242be46db83b61b6a4fbc1270f851b6e4dc8e41010d02c65748671016234fa17ec299094a) (ReplayFast.packedGroup 6 0x380471a85d9072e01b430087bd12ca049c18d838f1c360cfc3fd420581ba0b3416587950f0225ac0ed82048a8b0374359807f0f921e8c2d785b70fb217043ca85450b1d170606e82c90f0201cc36d45b780e6224a2d7c6b30436037209ccbcb02722f9a2d3c8570d2d164642b877c86930fac21f422b881a101c1ed4189851e062411583488b1f01cc1128e0c83cf01a421781e68b1b16dc301458b867e3d2404844a786d216b4253823e804f009c521401180222cf2244c0110911162600887448b0f004453444858022121226fc01109bd118600884608197004406544a1802212822c1c0110c9d0ade00882b68aff004475b457d8022394a06fc01101bd01be008806e8ab300442ac4567802235722a1c0111b61144600889a689eb004433244f180223452267c0111a5d126e0088d2c8043004401043db80220f6a24bc825130d0f661ec8d26892b227402544518022351421684848867082c5e443d983f207ec60443d7952231621e7c3d9078e0f541e786dc811f0f0c04743af888a1a221a9c4db0a09020e1a9808286c701743df43318022080c06e8dc8811f0f2c04740838852020a177c53709e90bb62218d4285bb05ec2c34287850e395a09dc4450a8236442d3813a84b7049c70d413f8b220eca06ec0dd027e096c3c887c9034600640cf81a1001e11c410885270a42059c3e082c50ed61df417682dd065a01ec16687d10eaa10dc46642ed81ba1abc11487c885bb03740d181a1033e04fc108816708e21484162877d0a4e1f043b5825b0f2206741e383d510520b7421f832917e62f9c1c982cd04620eba16ec0dd0d5e096c3c8819d078e0f540d0882900e610fc158c2cd0df1096e09f80dd0f3e06740d084710d5e11043e48189044a2aec34a8ac681bb037412d870b01ba0ac438d42b98a82110c6a089b885630ae4114854101ba1c3c040844305620b742198363059a1baa16ec443010215040c583d700da350404b42b1888602041e383d50e4610fc21b8eb30b1a0ac432142b981ba1a1212dc545031a037409f819f034211c4108844100fa096c15c8e0d00da1c6c0ce81a10712171215cc13f08e2110415c86b284b70bb45a040dd827e11c4220825b01ba0ae61138541152625aa158c06d0c02381a12dc13f08e2149c158869d03163d4c13f825b0da6104c3cc857f056a1e3212dc13f08e2149c3e080f304b50ac609f84710a4e1f040d0819f0422057c28c8d6b1c6e36bc13f82b105721a4a158c1a1033e04fc108815f08e214646d78e37034614840b382c50a4e1f0406e8019001e062c15886c70d9e1b2c372823102aa1ba4166807b0d7e08a40398be6856306840cf813f0422057c23885191ad609fc6d781a30a42059c16285270f8205b403e84410a820dbc15887730f06012c3e687b51e0a35e418b42b1856215fc3b342b19dda189c2de862f0c460e8c1708567092e214c2c7874b0562165206ec13f033e068435984710422149c28c815f0f821dbc06e87951ad638dc6d7827f0dc21f542b3875881bb04fc06e87a2857319f435b85670d1d096e20982aa81bb02040c5819d033e068423882110a4e1104290816702da1f043b780dd04fe075a06ec54505ba186c4ef85d90c020cc418d836f07261ec43de849b01ba20ea0dac97b059d04fe39e8727036a04fc396825b092a0bbc2eb863f057210cc397844308a1125609f872d044a1a2a15cc2b907af06740d0882885731ce409f872d0d16089412d8727036a0bbc2ec856f00da26e4397425b827e1cb40c687388273092c09c41b5827e1cb40cf828d051e0a043628743036a1ca209fc727092a1ca41eb86c5099e1d0c14582b9027e1cac118815510a61d242dd82cd0b6a1bbc05c825a899f125439483d70d8a133c1418726899f1c0c345873d04520a8424a8729027e1cac0d186670e4d12562a181a3033e09de13b82750a2e288a1ebc1a3033e0f5c5ae872888ab14d421b84ee87af21e415c813f0e560f640d1819d03421d0c1eb872704620a1467d8ca918d6366c0fa8cf885731c9c15c874908f21d0c278872705721d2423c8743027e1cac0d1819d078e0f540cf85110e5208c439e843f086e33e41298c6e85730ae416686ee85731c9c22a86c5092a1d0c097813f0e56068c00e819d001e0a4405c80d5099e0ae460782310e52150e14a8702857306840d18477033a0ae412681ed1849133e0d1819d186a0934608445588aa1d242a4819307ae35aa24ac4130e051156097801d001e115424a86c501aa04fc39584cf09e30a8438144cf8346067c28887290e4e0a0c11880b91869125643c84558e8611e439343d7853e1c0a09fc7270346068416386ef06ea1cdc08f801d033a003c164874907360f5c36280d50cde02e42c4866b027e11dc15c87390a6e19a40f881f5181904fe1ba8737058e1bbc09f873887af1c9c39c82c90e920b1c37783750e6e125423b84790e860a8c22a83d6892b0b243a48537058e1bbc0c083750e6e13441cd811f140201cc345447f816e0d5a22ac5c10b16068c0cf854b0a221334394849309461ccc39385fd01ba185a1ebc3750e6e14dc1cc81810c5e0eca1bac12d06e9000e22f800308fd0f4e0088904879b06342218348878b00d43098312875f1bc43aa83990ea10dd60d181a109ca0b121aec0fb01fe2eaa1a4c543154d0c2634d8690860f))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0d2809507a90cde522824d145d0ab61e18260835f06bc1c78aac835f097400e835704c20f0c0d78ac307ca0c2c2f2863707a2116c0e98dbd096611f419b84e7087e2afa12ec01d038f0fb426481a783a636f20cbc137142d030e599832680ff39145ab4053806a15d4061401d8a5205c40298351123209f40cb846709920fb41c7852d02ea036c281821700fe0b2400e407f82e2058c08882aa803b0eb41d58891003a005c0d3840b07b6078c296852300fe10c20d3c17102c60444156405380a60cb40e34053832e0d341c7805315322afc5568ab515720f8418585df0aa20ef4557405380a6097451a85df0c0a15440e38197069a0cac1e38043034e2b5c56c8ad506b60e0418c83bb0671069e0d38e50878f28f45128a3b077b0d6c6a8425d832e0d345688b4b169a01141fd835b063217cc2f7855b0bda39bc58f8d2304ba06e2029c1c7168e2b4c51c8a350bd2159401b8041034e014a0e3c197069a0e3c1de832f16560f1c0e38a6b03ea293a1e3ca99157e2abc5568a4b156a2ae4187835b0ff90ef60cb8503032e13245818b4f032d0c0e212856c832f0ef40cb838f065a0d3c48c83c70606010c04a8ac3155a292c1f28ede812b106420d824d07ce26ac04a8674883707e4537441983f22952181ca21146e28bc1818a44878f0f1c1eacb171542093457e43c78cee2a844d58b04877b0e3c5578b6107ce2d1c32e85e90b3a00dc1a7891915be2c820d3c0f31db9065e0cb8b61032e2d1c0cb81a709da2d7a0d3c1a707ce19742f28637032e0ac41a7830192322c82158c3e7049a2b6a0cbc1a7078e0f54180834f04c20cd448c845b032e0fec56e8ad1159200dc09cc24d0271065e1f38197056219745a98b1f049a120432383bd0832106c5a48b2b15dd0ac61f381970bbe17941de86370902093415884190836111c5958ae687ab0e3c0d38301032e2b845bd8b5707f618c432e85df04c2116c1ea43c7871e069c180819704c2116c1e3863109da2b845ab83fb0cba177c1eac3bd0832106c57c43c7834e0d3c19a8b7b16a60ac4181c3e7049a26aa0d3c1a7071e2b0c54c8abf14e60f7c1ea8199094e0f1c55884e90606164c2f3830b15590f1e55f8b2b153a07c455041a7871e069c5618a99157e0f7c0cc84a7078e2abc18083fb0b26179c6a58aac878f117422f83c7156913a61fd8aae894f106420d8ab116562a720d3c1a707c60f9c5bd41a7806602dc1c781a6888f0eb41d58b2314fa2d8a158c3ad07562cb453e8b70834f0d5448c82b11356069c5ab8b53163e16642768e7687ab116c22e8ded15690f1e48c8aa4871f07541c743b3849e232204ac09514b90e3e1d581ab1afe35ec457438988160f6a1bac0fd01fe28ca1b5cb2506b62c821b0c36b06c22cac0e38abf03ee2a721b0cb6903fe0d821b5ca6b1496298c0fa838114c10d86558838115690d7e1a68b6707022dba16acab9169a2ca45b782d516cd0ac61588a9514e6093453f42b19d4a2cc41258ac284c30d5c6f6834e8237046c4db420792ae11e44aa4205891636ea0acc43b087a12820abc157117e0dc445d415786e627ca09dc0a915e504e61f284ed0aaa361a098c4a701d20daa08dc8ed073626b2083cbcb17ce09345fb40d799b2093465c409789ce10fa043cccf18b6093465b407f865620a203dc18b012d01365cb804d1749003e06e8205001e021c111807f020e01ea03fc2230a8211146b9407b840a01ec0438131001e37f4758811b01ba088c5518383070a062c06e807f0446066c2a083a301ba111417181a3033e115c69a86430c72124c1af8acb1aee035c103826104fa0dbc3b3411b810e081403d800f01ba088c2a084450236142a098c0dd0f521e2416682c90de6055c3bc411b8316037403f82230ade025c08d87a90f120b3403986f28237062c03f82230ade025c2a0862b076625041d182e31bfa3ac402a811b06c20564098839f0c3a17ac4f18a750275046e03f8223088a280c31c8d771b22081c53a85531aa1021e03d8205001e150406e86a30d76046c34e82cd05921a0434b8181043a04740ed80870b5618ac3008acb1e0a25dc42580d706c21aac353833f06d5046e00780dd040a0884083c96b0bae18fc1d7407b840a003c2a083a301ba111417181070d4601ec1108e01076a25ac0c685c5072e13a42ec85d10d561654300849310960d7c4e886a680f7037434e807b0d02391c3034107801e062c102854101ba10dc3ae806d09ce06741e383d50342041a007c0dd040a111435782230236003c3c887d1086e2312007c11b001e081406e87d10df20b1c2c8411b801e0ac4357820501ba01fc1118445033a06843c888c50d32395203dc0dd058e169a007c6af040a003c0be80dd00fe088c03980970ad235dc6c880dd03b61df200ccc33184a0934606400f840a0dd41c4817d01ba01fc1118073155639542b585850fa20064097800f00f6068c0ce81a1059225ec08d81390e990e2609780dd033a00640d0800f0d760b2403d8f610d3a0e2470b4375840a0dd406e8445071e088c03f83f8871f14d406e86ab09a20e6c21b8deb0cc1081606e86b30a8a1bf410d80dd0f46111c1d487c905c608143ec8537071e1e54163878109a6076c04385ab0b5218ac30085131ea23aa4425849306be1ef44e887b0871f1f243d182050fb214dc06e83b512d6) (ReplayFast.packedGroup 6 0x390c58e41e183c208fa1d5c42b064d0e3e26f8392870f318c616824b197d0dd6338845914f90dae59f8257049634021b0c15f1c7d0d7e17480e302d50cee19f89ea86730aec33843378496391218cc6211b2e3b1a188c06502d50c061808311020203f46084311973203fc5c643018cf22e6a16ac8ab12123974025400180021142169c00113850236000808c855b0004210428980022ada052c0010149054e000815284f7000475a405980020162130c00108d50976000897c846b00044e442238002216a10fc00113a9083e0008ec483c3000423641c7800225c20dcc0010acd02be00080ae835f00041074141800205020d2c001046905de0008c7a82eb000427840a78002029a0b8c0010a6105ae000817682c7140c16c413989421332089cc6d04be311a05ec0010852114204bc11f16b1014e1e1841480070f94001404580521d8201fc01703d100be3f887ed06e21fd200ec0090aad00060008962802b266c4ce83971345000e1278310800300540008045003a0eb41d58b5b168e000c01f802f14fa0d3c09c8aaf006e28d42f48a390aca2a5a017c001168e2d6c00a8045003a2c840298e45155e04e45b084b507ca117c1c34003802a0004022801d000600bc5908053849209145b08139155d00be0008015008a00740b883ad02c60eac53e834f02722c6455782bb15e2045c09d81f314bd000e0008b47002a011400e83ad0756000c5908a7d069e04e47228aae800700045a38b5b002a011400e81710a5208bc13c8e45155e04e40b58b6115a612d41f2825f000500560008045075a0eac4488351013624645a38a891642091c04b8b5a8003011400e8171075a058c29483ab0002246413c802f0226224404d801500a602f45438b1f01fe091c44a825f15a205ac51b8aad0bc6157c31a40bd80a60eb41d5802f1122026c1ab8001123201140ba8a7f01fe00d42ee809704a217a45528579158202f409b8a5482eb014c1d683ab005e224400a8171003a14a4000891904f201140ba8247048a29cc0b58a7715ee28720bac053075a0eac0178891002a026c00e816302e2044c2948001123209e40228e45012e29cc0b58a7704be22540808a1c82d71004144409781fe025601a8b5480a70eb41d5802f1122026c1ab8001123201145a68b29151a091c029813714ce2b0404a8ab8805f000448c834d0a52007428d84cd02e209e40228163022e007428d8163012d0006022801d06a20d3c09c800115722d3451a85df0bd600bc5958af502d639f40f98a6682d72cac57a842303ea2dd2017c34f06a20b545b3835f163229d415d8af4800301140dc8001169600dc51a85e90aca0b6c51d4001837200bc1a8834f008a000400e8139034a067c20081710a5206bc13c846907b62c641d6816307560d6c08b816b16560cac194817502020d8446041759482289c0fb8a1882d7058c0b583ab02ea23c401c832f084a10ec4388101144e07cc50c417582e20074294827901520eb41d580d5058e05d4288821f14562c24080890282eb05d40b581e100ee01aa0dcc351069e011400e813902e214a40d7827916322ad41ad801d02e20eb40b183ab022e288408088c311820e5c1cc88c7059621ba0d7c351069e011400e81391a4606bc55a8aad154a2884751802b15c906be0d78b4b00fe2c920d7c1af163e28dc7518101008600a4749860a835f00dc51a85df0bd218142b28ea305b628ba0d2c01d02e214a413d8ad715322b446918a351592177c3028ea2827305c428d81630a5237844ca841304f6045c04bcd6b114d00061a78351003a05c429481b304f6348c0008d51012e0ef41b58b4b04be06e42d085e7061628d450283e1156a298c73c8b70812f0d441a7801d0a5205c40d9827b1a462d34594825f012e0c2c25b85de812f2d341a7835107d206c455c4001869e0d442a885df00022d341858a35140a0f8455c8a671cf22dd2000c5510bbe17bc2f6801d0a5205c40d9827b1a46025c1b58b1f164a0c2c18683b900020cea04bc5f30ab6097c0dc4045803a05d40b8816302d625cc0d281af1636071c5668045012e2cea022c01d166a04e41a68b4507ca0c2c2ef859f0a52146c26681a5038e2b34022816b02ea05c40b18973075a045c51984bb036e3a641118b00838f00740d78b1b02e214a40d28139166a05ac0ba816312e600bc28d8a3300560c342ef85e90c0a16747518b3b069a13345a28dbd03a22b7c55441af834a04e400e8b3502d605d40b8816312e60eb429483ab14fa0d3c59d8d2306b609ec4ca8aa9146a177c2a886051466010c18c83bb06720e0459c8b2b06560ca45758a5903ee2d0a0d2c01d166d04e600e8b37003a2cd454185dd0bd2159401a801d02d605d40b8816312e60dd47468a32812f0d6c1de8e7f1cdd02565a68b2900ff0fa412289aa805f0fb4156401d803a10040e98d67005e01fc5af81af168e00dc1a7826116c20c0422d813880ff06bc0178b4707d20c2c2f2863707d609741a7826116c224641e88b21012e0ac2017c01d038e007413081d3078636f422d81a5012a06bc2598807005e01fc68c8b04834b0d5c0a6801d06ae074c13083c3069e02ac48c85230a363d141968dbd1d42069204ac01d06ae074c13083c3069e02ac48c85230a3636f404a8039029a0cb475080d5034b141415182d2812b06bc1a78919066e)) (q (ReplayFast.packedGroup 6 0x76407a827f07460e4c0fd88d7009602e41b585d1059a135447f41fb8a7a12fc32d86510c56170c776857708e9077e02d82eb0212001c0e9821305f6003c0ef81f188da0f6a0f1c0070212314411383b100b6074c10b837701123a5c13f835708ee12f432d862b1dd904260f18109179208b402d81d7041207c408a80d1019e14aa0f8c1e30212016c077822d1c9e0f72084c23903c6016c1168e4f07ba16ac0eb8401000e3afc74b83010a4607c40848511060e3abc1e8823d0a3a07ec63585c7046208a44564307882216ac02d800f03be21341ed422d83c608b40778c5100b6075c0dd824f10cd08b61168239800e016c75f8e97022908b60f1805b044b075c0fec1b3037608920f1c05b03a2078c24e8e4f07de1d8c003821706c20f74109816d02be35ac28b854903fa15bc084851106da0ce406d823883e322a411487e483c70fbc3b1805b000e074410b8361076207f40e8849c82a7180c10c40a7892e09dc2c9405b8432016c15088790b26029c0a98d3b1d9e03ba0a9c0a70432016c43c85931b5e057420782a1080607443b183070b1e16442c282830a61029e10c805b10f2164c20782a1081236740eb830110f23a5c09d801305fa073202dc21905ca08b402d81d5053e0be417d8bc903e20b34164815303c605940b6800b014e161418a41f18b22125c003821905ca16642e8856c80b708640f8805b043b075c0c982e51ab636842ab405b843207c471b85490b32145428b822d092e0fbc0e887631c4a10142c7805b058e08742c8405b87de166424b85911a660b5c23c82850016300402d8b031c4507c611684970b2607c40778277852216420f8c593045a125c10c83ef03a21d8c2a282cd058e16642c885a1043611e4148815503e2163c02d82768a8b164c2c885850b4d08b624b82190a8a075414f82950b223b742c7822d01761614301c2cd058e08742cc422d9dba164424b8219135239cc1e083d1058e0b2424885850b3211e4116454584320b942a285930326356c6d08d710c01151624e81d106023a5c02e833d0b5604045f1449d83ae3b046ce44758fde38b43f3436788ea20e4401804b01b20d9c24e4475897a196c328862b0b863bb423a41fd83fa1512300c55703ad17f65478501101217ce172841988322a3a2f7c88106e624ca2f6c2e500ba32d41444419883236322e7c20f1acd16366bd85ce8a67281c4e3858d13ad144e29e8533142107f628981fd0789178e2e8835687d30f941f48631191117461f6825d0921155e200823488db09742ab4301860207ec1e2846c8b9f0cf42d580fb0175172e2938519099902d605a8d4c89c33ab40ba443188621182162c4e1058916e628f85b889bf137c0a945c1855a10fa2dcc431095916de46880b911f516be2728d848b5716ac65581ed18e516ae0fd881c8b530fc4581843e8abf157c0f681f917bd08760aa821b843a20fc10d896e843b08a410e881a8b4f0a4429845a183c6079400583c11a65163e40c858e8b333b4c114821d104d16560c88805052a35ac28b82cd058e0fcc536843f1a660f4400682411d7209e22c9ceff045208743f04591902e3bf22c2c5851dfa3bfc05c8f148b1f20dc10d89688b0b08a410e8bd48af701cc47745798ce20d522bac1a504690cf619e81fb1e0515be5fe81fd1a15072e2568170808f11bc2a484fb05d6084c69b8047039511be4318a8b08dd15b623c83d88a3b31cc28e8c3a8ad7151c10f42b3900e15a463e82b30acd15a63ef82291115072e0d281ca8acf203c114895282633554098455f979e313a255c99109560f6a1b5cb3f06d6369c642455b87a207a223ac8591c5a20f2078c475015e0d04078455784c20d520f8ccad03e2343a295ce37032614ac2a482d68aab36dc197455391de26cc77889ae878b0f145c980ff1779144e5e28b7d01fe2e22136c54706a5093e142828f0a2508e66008531049e33e40fe8bf8844b0ec46288239044a09b428945458a8a07f42364545978a2e12298cbc303fa30ea136c22706ee09b2235c3f312f211ac164813483df2f0c0f78c1e8a5b12dc1aa44ad895a12a41ed452b8406037417581dd0582126c0b54511897608a4017c563005d042628887e2820b041446840bb81760422215c42b02e114a661f81fb1825142e24783da84db33dc2dc865108f63b5a113c26d044e142a291cd0b03f631c228ec24b19f10c5618a8bbf03fa305228dca650425144e41982291379144611488a28a1708a4424428798ea07b46564225844a089c14344d584522104428885d10c2200c16f84d50c6511464278835107a21642218f28838f071c0a4814308a113c616082ce89d30b04032813489bf0b040b544b7840603741758501087610f413083da894f13ec280817088db30ec5db80fd1a1511ae1f98dca88bb0fdc21f43b18762089c78943c5820203ec61f43b18fd208a445b4239876208a42bd400581fa08e41e285e9000a15940134215842a17da193c05d085e36dc721832688a303c40b54287850e20da225c0a903c10fde250817487af0fdc1eb444784a20954634442198d2349467a441b97a6274c632441989f6083a20ac4df07190fee128825519090ec61d8844b15890fde12b83f687ab183c66e43bb81de0eea1e3c3e7006629e21ddcc8719990eb641483ad1b6d0ee6295851d099904e62428138875b) (q (ReplayFast.packedGroup 6 0xd601a8318860711c42c4408f87a2023a180c0071d650b8e00784f48403001c10042b38a76144a0d9c4e3067503a60748342834b06cc0d2401b85c6006a114c22907f10a960c788de8447107c111428983ce20a2143c2d501b109de62e8cd703fe2faa13ac007181a30c40ff8bc084b30c8c448424f992633741de8ce8847330a462e824b197108ce66c8c5d04ae30a2116c353069a0e32051ca810b66028a0cfc2791e82133a027c04f033e09d2113c3f709120ee2112c489099904a600b81291cbd08764c28967130625840aa896c84370f44216810502e102be1a880af112108562558170841302dc1eb41fd8a3e10c20dac1b505b1069608781a4813314e42778099138901ae0b2806b099d07ee29b8de683f308fc09241f18bde24da0f7c94b111e0dcc4ab41ed97ee31a40f98ca681af035c62e41e5800e2fac62e81f3193d078e0038c8b1889077e58e82151b6d0446003811083bb10b40f241cd800e294458981ff153d071643d8881051e22320bfc91b111e0a444ae41539016054c0fb87ac82a72f340fa8bdc822303c466b4109800e1a7a082c3ff0961029e15380a681e3001c30840ef98c6391466940d9800e08ca05dcdb90399029e0038ae312fe2942032c0070be9011e0038d98801300d46064007801e00241f58007100a20242fe8879096634f403280a705321324023846f0a86139c22d80bb1dba27342af83e513420c2a05dc007001217f405384c906ad029e0328007001217f440488050a9635ac0af8d370a4e2a2c28184cc80cb001c00485fd101221e41f584251b960c0c16482cd03d2002c00b850880b7060c3ff400780120fac007805b00ca001c71b829f0a32152406c8dcb03ae34dc0de80890ab20d82003c06500b600241f5800f014e074c15280070426146c10b840b1b960c0c0ee808b0ab214b2053c41300ca029c47a805b000e314406c8d3701120d8474b8867049e3c62053c41300120fac6e5850100ca0bac27d820f0606001c25b834e80cb016c10c829f043a278402dc00907d6104c00380a700ca016c0e982130a360b246e5405b814e019472784130816016c05d80ef07ba3c62077c32d001102ee003800907d610946e58303096e0b3416481e90016005c0bf4065814e0b9420980070816016c00483eb0b26125c03280bb04fe0bec14a858f0b22054c2c280ef01e20b2410d82d30462214c2dd85b504b207b40fc8bda81e3164400483eb00ca125c2d48b650b3103be2c282fb00120fac1728007001e3b74077843b03e103be2c8800907d6019424b85a90b3211e476540bb80120fac0328413092e164c053805b017609dc78c40bb80120fac03284970b26164476e82910176161416685a90b3211e414340bb983e07b4608406580ca372a053c413000e086405381fd0425029e10c82eb0826001c00483eb001e10946e5850109f605c425682ab0826086402d822480cb1264164821880b700244c481d114da016c20980070426086424b80a71ae207bc2c2859102a616542c7405b801229b41f582a71b960c0c235850109f608641078413000e14b2027c4ad04f1002602d8009101221e41e480bb01e22f24009800703262014175800f00ca03bc027816b00c2022c2ac40ef81e202ec5d7805b0012202443c8c7d032603bc6b584b50a9237441ec406580b600244048879000e064c032880481e3016c004880910f2001c4028ebf1d2e064c032c1150222013e0b685a3042d004e0328ee88013041417581df02120be407882990012016c69e8baf0ad234ec07e83151792003c26281c5041a10cc07a8013014a013c42685428027004c701801c838b0bac144800b0026005c4c085888213016c69e800901de15a45d781011a7503c605d800900b62ebc2b48c7d06ee159a05dc05b1a79002602d8d7b021204140e28edd001217ec05d833d01fa15a2004c4c509920bac007836302ee013c2248543041a20247578d3905f20a6415d800901e2020a0e2c1e300b6042408281df0a9635ac2b4815f05d6004c02e8ee70b1a071409d82fc83c7016c2b48d7b1d2e0c020efc05b10110426003805b1af604240828ebf1d2e15a40ef833d0bf603f405d41df87923abc16382c90ff20acc40a410980b60abc003805b1af6041475f8e97060215a2082c80500b7104c02d40d987de07443b18361042d016e003805b0212074c10b815f02da022404580d9001e156408840d980b604240e981d501b2104420580070426085c04487bf05d62ebc288810505f6264409ec5f7065d0416628822706ee0ec206cc05b000e04240e980d9042e05b40af80891d2e044206cc05b05d6042400381d30426085c04481e30512124c17d8e4f0822102c74b806d0f7e076407a827f03be36dc0fd839304120b34282847701b204144308229141d0416082813d045a08a429d8450845b16dc299413d8aa608a441640d9874604f446b804b09aa272c43288ff13b6036476d413d86ee14f425c86510b8611d41148875115a04f44654209800e016c17585e283f7016c0f18e4f08160bac084800703a6084c10b80891d2e10440ef82fb1b6e01b43df81d901ea075413f852903f604141c98209059a141423b8367045216dc4d94209800e178a0fdc05b000e04240e9821701123a5c0ea852903c6393c20582eb04260a2420881df05f60b4c6db84930f7e) (ReplayFast.packedGroup 6 0x1062022c0531a7a2a3c6e88049008a25644ae84371a1e31cc126825719f230ec0548241057604ec0a9404586ee222c4478479008901264a9820712ae011621b8d0e800310342038007008a024c00089150e0e21ec48b81870092130c062817508821832062c40d0092131c26189170126001c48d85c1018901260038049076a2432024c6bd0e0e152c26684a1009210ec4794049922e21ec48d843705da243a00fc01f1905000602480450126101c2068d3d000206142528f410226131c09c848302ea12242bf80e88273024c00385c10272001c1468939018a24f2089c0490002061402286bd0b9615ac0894185923a0fda089c007022604e644483b51101044e1468939126e24f421b82ed126102661ba834e8003012402280990916011402480990986152c0498007081a1704000888b111e031621b8cec8003024c261840d0a9617042038d3d018a3d0408980010bf5044e2618f41012610342a585c11a7a0bf4234822b01d310a42fd40c5885a320c1e282451a4633fa05eccff163204ec23540998a96024c2068d3d0d7a172c266821f01320b3416482d306d600744c080bd022609141298d00817b1c2405e4099800e10b418e843f08460264444888b111e17341cb8c39110d02661418923124a0bb448f4049888e011602280490132245443d8e6306e616b44884099800e031404c8889111622044b585d70c7e122c229888e818b1af42e5809911020a0443e856b0319026648e828d093901260228407081a0b942a58099122a1c1c43d891706e6040448884a3027203a471083d1055a16b448d8049121208fc21b8bb504be2e7a04cc54b081a026424584cd09461c4c05ec205094102662a582e5008a103469e809908ee130c2e080bd1112222c447843708aa0bbc269846e817b101c08080c506e606142d680bd128d061621683c5173a348c1228bb4817b040438980bd03dd031608084070e2e254c4ab80bd886e0f145ce8245090a2ed405e813b061102662a586bd0b96133410f84a30e2607bc25080991112222c22986430c7618ac324860709e621ac138888681330a0c4918373124101162068d3d044e11dc26184c7008a245448b848b123610dc062890d05ca17046398e451a090116113848b008a02641138477030a222c44080c5111d06160228099044e11dc2038373030a1c6c49c895b128e121432f81b3129d061604c8045044e11dc003818503e224f41e6894283e3131c206822f05e2372c21f8209067603a40fc418583e203140f74045844e122c0c2888b05ca026411384c70986101c2068d3d0966223c2e0843718e62edc11883590b5a012464c80450ac218541be4231886e11dc442845507b2134c163887e830b089c24582e5044e131c2618407081a34f42e081850e3608c20c2c2e5044e130c20684c70b82101c69e8185045e1c8c118c471090908be21b8bb701fa30ec1a68a1e830b0b9426184c70b82001c21981ee8133089c23b888912a608bc49b80990916255a04cc185000e10dc04c850f0c8908be113848b05ca254c4448227098e130c203840d0b82255c21b8bb701fa30ec6868717069a1214684836d082a341c1c0894c844f103435e85cb044e152c266821f09461c4c250822f10f622244458231040a223a118c4530c7a190c2de862b06c6181c236422f844e152c26684a3045e0d9c48a422f881a089c2a584cd09461c4c25082051a7a0ee42e586bd044e152c10f844b01ee1334251849303de08bc1b989471242114c31e86430b7a18ac131860704622374163892a845f089c2a584cd094607bc2068713093e124c35e85cb043e001c20389531246251429a82e1074e114c31e85bd04c60c5c117892d127e110c69a84d1129a3c042d785f7071d089e1dc85cb080e103417b86c11112222c4408475111e089c0ba42f78b96101c20682f70a8e13342518713044f081411342f7800e0bdc0c38373089e24e44ad89471abe17643158e091df2253a227c6bd092e07c449e84371262113c4ff839d126a3af446d449d8b5a07c224bc007079a250c23ac00708ea357a17bc007126e254c4ab818505ee11d62eb863f08a5112e5cc8bb9049a095c5d8844b172111c605e80d8818b001c6af85d30c920312102c43b0409012602488e688df21fc236c2c710d511ae15d868688a7001c21b845288ab001c21b84551b1e114a22ecd571afd114662a8437063a36cc1e24447800e3322219c437199910c61248c58885b10b41418dcc885b249421b8928831b001c447888b1112220c4408437031a110c2e2433b87a20cea215c3eb080e1172210c4450886238a20fc4fd09ee072a1b8c8b306e222e20f1c1e3192510661e483eb0832140421f4403829605140b543f98a4e16e21fbc87d050222021eec3f1055a13dc21f43d986e60bbc43541c5838a316c6138257199d0f5e141892687ab091460643cb857620a21decc5b184e092c65b43b1889a09721b6c427085507162238c0d04a630ca028c1c500a20a4c7a7405180a224ea1b3c37312210d8e442887f062e21f21b0c8b106e627721a1cc61197a0934672420985d212941564019841200620e5c2e9039500c601b803080a70f2c029433d814e129a19dc3c3087d0c8e2a18216806300c45e54035806a316218cc029159d0c561ec8420860f001c1ea4011801e004217ac00705e9)))) (q (q (ReplayFast.packedGroup 6 0x3dc190831f070a0e0c02e82c702360de40a083970036262a08dc2b306ee006c10e405d80ba0acc1bb801b00e6239204cc04b011e026432685f9058e07945188e4506ee312c4b081db132502660258099023603ba0bbca6d06ad029e0d581e0813733bc65f824d18c5026604c8cd4811f023c5d44035806a31746148d47197100d6722803518d102667228c6480af0264203800f07d6132426284cb00ae0f4c04d88091c3a10ec1ed84e7069e3cd426484b3065a05fc053817682ff116c33b844d040605fc06b8107061600c42ef89b50b3e337c63481f3194e082c0db8c9482ff19dc0bf8cd918ba2ea424080290ae505fe01889b501c73914634409b8132003c26484c50996015c20383eb05ca088c1ed845b000e0cb416684c905460b2417282231c3a139c259817f02fa294c06a81e9004607b44da81e480af0fac1a4833b0b82372c211820905ca0bac173810f147e08640cc82ff162a28a45718b070082211c01580570bbe17a42a7859d0136090c57d809f040a29ec5368a9e8133003c10f8a8f01320fc41e48f3f083e0aa204cc227043e003c15480e307d60f246c6867b031a38441948098844f0abc10fc2fb0be500d672280351819086e1d183a7075227c210bc4c91ba1084643989d910ed08360038276840f003c191420587ce0c620e6c0a7039907be21481ee83fb149c0fe41fb8852086a0fac3eb0711017602e88fd12020e5c47c411b90e20ddc08d406b895a01aa008c863067600420f8c07311d9061e212834880bb01741ce8399141901ae03582788127061c04941ef841a31220efc2e904d60ab20e1cbf101fa2e0a0dcc2e30422059c16241ab85ce08ea0d0c233137e035a0cdc34f02fa0d2a0c6c461056906162cb8c8e82ff0d5c5888b270b9d05f6297835682eb0cc4108405d80ba284a055c357069e02ac6d54163866234da0a9cd231aaa0d420a0c2b30a6e150450a4139899e09f2094c5170a3e149c10a406f80de051a08bc00717d1044e3268a3081ff018418840fb9892137a074c07900ee126a02cc0591c2503860038c31183607dc5e040b1877a3912035c16d00d5025e05880e1012e22d2070c291051a27b2062c4dd059d02d61e18d328163012c4ce82931141025e14788d2812b05f43f84093831606043ee405d87362822028c3e10872361a01cc4870a15007e6d680510125000601c801f00020454732805d10f2003c04a8097031e033408b80a386520ada04bc00f02c6172c215843b05b102561f584251b9612842a384cd07ba083c244405d865a00e60008039022a36cc08480d90bf6044401583071c920b6a01cc01f081a000408a80b90072007c20381df065d007e0008115003e36341ff83eb1e7e2a3c6d9832d0679007e02e8095000204546d980b91b42025c690882901c60ba40a0801700be16b4174805305b237dc1a582cf069e137400f4097812a017400081151b660a1a02ec05d054e106202ec0950002045405c803900ba34841e481a11b6602c46e080d1019202d40e180970041017604a8001022a36cc0514039834200e402e85250936050204ac001022a064c6ad81171ad6038428a854900a6292406280cf012a1562062c001032635ac28c80b91ab6045c0708981042e0b9420c8115037202f60f3832e8173057c6f440b59d9a387a058c3cb059d028e16a83ba812f01a4197409582520b5a049ccc906ba30b2047ce45172d01c62f0837c80a3040407f8b8e80932eb45cb81ff1705011604f8094803f35a427f820e80030004022811318f2012448a801f00e201446fa82cd11b221ec025828b011e2e6c33c82c9069a2c646408c7f18da0e64051408f9c8a152428184f91776344468980fb073207fc0fa8c3d1226300c657834d064e08b2038c051059a236448a808f0a92024c22e80711901023e02882cd11b22454722854901263444038c399122610641a9401f90f631e4028817f086e01c46fa85a9003d01c6025807111b210dc22e808f151e320a047c187058e242c2698e4503f60e5c48982710692344a038c437030e14f4003839d05ba19cc0fd40498002044c07480c500a2011404b888d01720b3443580491bea02c4442808f04a2091c63682c900e221fa058cd4d016a11a4770408f90d622340288885011e304c164824510fe30dc038c0710162221a047c86b00a20d34243848f017a023c5cd8c7f190231dc636839900563602047c245011d02f60548ee0811f2ecc67e8e511b7a325a024c051009202dc1fd8255048e35fc680808f001a3b8205cc17f086e11e405c8df50b52320c1288245017a30fa05ccd17067602e46208e1d07f502e65368c85048a34046c1813b0576301c0f98cb2812f000408980e9018a014402282910272152416688e10172054c247871f0a82204c04b819b12a2241c26d857d0792072a0a9c29100a20b3447080b90093012402882c908ba0d3c6428671048a3402024c051049201246bf81ab001a00f41e18ee1186d0126124825300a2304c63682c9009104e60bf8a8f1ba21142089c045088d01260298d82808b0004024881f008a16b406240e992aa0a4444440c5818a2234142887c818b0a441eb4049809624541bb887a808b34f4000881f000e01140248d6907fe10044218369069a35541de4049800234f440f8049069e0d5c0558af3077501266c68db902de) (q (ReplayFast.packedGroup 6 0x4bc01d804f01320b2c05a821900be229c0658d9d029605141df81691d81017e6638ccf184e0ecc65b404f809a0b2c01d8023024a0b340278e79016a032c736811a809f00d4166821880770b2c026803b07e6008c73c89bb1d7200341aa86711a9a09e402784a9084601ba01dc04d004636ec165806b1b3a0f0c01d85791a9a09e40cf80e700be0d54037c845069501ae75c857904f10136523804d059605347568dbb006a02f40db404d859610f421d80350932008c092800f01a629b4196832903ae0d3c338806b0a02050c0a484fb039900d6165804d0046049400780351d5a022403782128113008c1658035009a36dc08a814d065d00d60628089018a01340c7800f0a4e14642908035029a050c06380cd02ea028c0d74035809a008c09780cb0af200d2065c18f080a053a01ac0071cf2071433b8034811301340118125001e146c037cd37037a05b4044806e818b013421286190026386a026c023024a013475684490596031447a8f33037604d453681d6818b013416580231d5a049416680cb0826229c003832d018a075a065c125082601341058ead0046049416688a7065a074409140c594da02d408d404d809a008c0928d65037636ec165851a8133151c0a0404d824a104c02682cb01320534007832f1b6e032c69b4099859a229c02682cb0046139c0978007199a333c6138cc707be375c1d985e9196e167405a83c718b5013616581250a3606fc29681250596146c0de800f087a013406581c680470b2c011867101320d52011c0df0132001c097801b018a008a06fc01b059636ec09281cf0272026400782cd01c63ae406f82ab0af209f2071c01b059636ec09281390132003c166803b026601dc07480e28267073c1aa867104fa04ca09cc01b024a003c0d94099824a003c00d81b3019e006c1658dbb029a003c166832f1b6e20a4155803d0ec606a41e1834f1b0613ac09c8099150906ce2078409098a07b2092c00100360d5c165814d1b6604920aac12f004504a61d283a3075227d410d8129067e0d42094c1f3069a086c6a483a9074a0e8c4e089f50f3e390c0d989cf025207cc1d483a3091a123c4d289fb02aa27f20f9c3a9074a0e8c4f789f4828f085c27f814683df13b415840ff800e208204ec09d01fd04a604e8128809b027402641ed813a13820f5c09d0c0107a604e840283cb02741b641e3813a0ec2057c09d015d078604e81fa838f02740e341cd813a15d2046c09d0119029604e80a482e3027413d416f813a09820b5c09d04b905a604e8234824302740904161813a05c208fc09d02d502ce08f80b2817b39cc05e4147813a173c27c82168267282c15540918946024208cc09d041d043e04f8247142d03ee04e83eb098e130c20482ad0912170207cc09d01f5030600381e281430f8c2cb409d800e030453d810f01f2028457d809d02c22bfc123825f0231027604e806d0399028651f82e705ca293450d8b0b162a02841f28d4b0bca18dc0998a171cd61b8a099c25704aa2a7c0b08afe81f302740368a7b147e0b940b48b13026603e45268b0b060a39ec2c040f9813a01b40e68afb14f60274099810f02de0ba40b08aff048e03e412f88e9028e22520b0c1d502c105a60b4809d94a235c404e416980da05a40e640c1948e03040e6416182de058417482e51362396a08cc2e905d60b944af898d0232263a0efc2491cc105ce2838bfa80c305cc030417d818205f20edc02b053906060f58dce80bb060402e41b7867a20a202cc0c100b106ae24588f2834310441c44199800e30ca0bfc24502fd06361f082f28263001c20d8bf303fe33c2030c0610261062600780de830b003c2c1412982520da2014c3e700523a720bfc007198905f676e814d021a042c02c417b963a0cba0acc53f097104d675781348283141426c84d70b0d04d6009814e82631efc0f78170824b1554414411b9996309c5f48cc7196e1904667403f90520f2c01f823a802f08ec11e80170ab5046611085bf075d044e2a3815908760892071c4cf0555013628084fb009900b62f88c2a804b00940168b8e81ab0d4c1d58504816b08ec11e800d016903161f481188187031428240b387320bd204cc325065d019e05980670716030a04ace431b6e07a4271838c80eb335c7228c6680bb05ec04a405781c6336202ac5ad0261008e00c80348037006c011848700ae003c02e404d88760852011c0570826001c02b802301e60a6c1ab834f14da355419681d30cee015406b804d0062044a02ac08f0bf21934518818518b9008e00380230036139c02b800f0556140427d8357069e29b476e8677087610f40e581f508820d042268473037605fc02a80d7009a026c326802f097606240188a3106ee175202ac49501dd008e00d84e700ae003c14a829f059a0b24196800706ae0d3c0be80ab14a6172406a8135004601541a0805d887607d202ac67700ca079424a802f0626041c3c780730bca084430f83a106ee0dcc47b401b80ae0cec00d84131061006e02b841300360cec02b854d08220d240be8dcb05e2015414d81f880ab0aac0ef812480370cec02b829506ae26fc0bb829f05420bec1728329065a10440e983491b960bc42e0841705c630e4249810506b2001c33b8065013206840838343009a1e3c018830d00aa19342ef85e51d3228c403a85eb0c2a) (ReplayFast.packedGroup 6 0x21e403e403983ce0142007c00f0071027600780b08043003c0104093801e08aa048c00f0b0d0226007855880f3003c1ed405188b206040ee812a809f04040c64041800e330c5f381f7193500e609380910e8205744784035838a021c054809c805b15ec41740279bfa17fc6f14023838a04ec043401d83ca0cba004c0271b461324004800d1bbd002600480271b4a0072004c02d00da009c1f684c9034e262400e800f01e6006c13f84770922139c1a88335014e051c27f829b053e06847138007036a105c0f08207001202ec0ec8cb506b2028c090804f02f2124c0118239191e335c62e80a11751008e038830d08f6008c25c85e50ca6196430a85a50c7e0dec100805108ae02240638420805b009c00e800f09920fb40a3829f006a06846d2801b014e06d4217832e804f00740678059069a262400d83ad065d008e0ac85db145900761f684c90046124404982d905f6118c0a3829505f20b5c0e980a7109a078c07a81b900c2054400e80a48047051c0e984c9081626241f680a70126006c27c84870046013c01380390bee0cbc742802d020a224414a805a805b0d6425782ab0592001c7398203005a01042f88c45191e0cdc646404198be32ec19b8cd0805b00b460c40398992008c0278487028e074c4c4801b07da0b8c00780d306560a22013c98901260d34529801b007205f40644023890e26241f680930046009c52983330073006c0be8828804f001c24383ed0046149c264814703a6102c4c480a70036002405d80db00f208e418685e90aca02f41e78039085203040848041004e1fac60640bd89922624003800907da029c0a381d30a4e121c01180db04720c342ef855100360d6427582ab059202f40608d51060d036e05d801b00ea125404784eb0b160aac03785ed018203c47288e451bb502ee1c380ee81271324006898907da1244232801b012605340374093899200341f680da811325d44f484450a76115a032c37f02f501760c5813e80b7116470282ce809b0174049805a8023006c000806508260fac0a880650652037c1f5886306763d4c3b181d701aa0d3c044815b02ba057c0c8804d002216b400e80ba8113019419483eb0ec603541a7833b1ad6145c06e816502ce050c15e836f04f20044044819a81bb218c1f58f53009a0dbc2d6816d01b9037e1f58115032602e46d08d5b0ec6037600881ea80cb104c1f58f530876140c2a484fb1ad638dc08c815b02ba0f6c1968329072600341ab834f01562154529800702de29f40eb8683010e125403240d588263a2a069c1fd07f20412058c0b1080e006c08940cd821a065202cc10d02160162065c54901a9032604a817a804300840de8302818f14f40d689771b7e05ca062c48b04d9029e0198e94813b029c139809c816b0b4404cc00d059d021e0438099086231a2058c3d30355011e085810d023d001608b8047000e048c66583f30ec6021409b8007033a33240028e8b01f637d2002c007198e0fcc3b18085199e0f940028ba6811b003c068855901920232057c0af108d00a61f38253096a39a401440af8bd215940ed40ad98ce093466140a381ca1d7a04ec161057e05c204cc25302fd025e53e85ad1aa9023604e816281130b5c78084e50ae20992042c007184d01f60c482d880ef02a42cd406b869e05bc0cd403b80762eba024c007009101361c78a84807700ec71d85fa8067054c01982c90a1900ce01980010916123c1358f3f009d00ce281804d001a0b3c11b88d5091e140c0d1806b0ec600cc25684af04b20fe2019c1a30a0613fc27c803280d713fc28184f9034601ac019c04f0afa0464019406b84d609cc0eb404d809a0aec560806b1dba03cc18381110212010c725406b8916123c234800d009a3a1411f808505920aec56082bd09fe13e40d1832b08b20fe4027857d00ee01ac03e81d680d7099c056806b011901f652b8269032a023203bc0771122210c15780f30222042472880c080ef06940e4406b822a0652026c00d08d23a1412040379a622502011c20301ba150a006c02309f2003427f8022801b008c00681191ad100360118503004600dc027800d00d6001c011848b090e123c01b8189059a0b2c03b807d095e229c11e804c80fb0b340118189006e123c245800700d6003428b82cb00ee147c00784bb005e01f40448097114e072c04c806d105209c40bd40999576055a044c495077605341ca83bc80ef147c28b800f055612bc13781cb00ee12ea03ec5d506e20dcc1bb89e680f3330c633824b186101de257802f04e201bc0f4807d00da39542ea82b906c101be0bd8828801b07540118037009e13e427f848f1a66003400381b100d6122c0c4800f059a04bc08c806f0072229c13884af112101be6668c27198e2e9c1f0800480d701ac0118ac1000e00ec16580ef06a219c41c3406b800e008c247812f175e06c4699800d05962ba46768cd3185a32fc1f0810f1312332202fc1290205013e27f84f902c101361dd8c5b198e0534058403b829a2eba01bc3fd00461464293800f006e0cbc0f28038806f0ff40118527001e05340a584870afa00e42138845001e0d4403b807901da0d2c79080ae806735b419740098066002462e4033806e00cc6144035819e0a92011c04d059615e40268035059a0864011867702a9008e02680350046049400782cd09ce))) (q (ReplayFast.packedGroup 6 0xd6408280608007006c007800d0326001c106801d062a2ebc0798829005612d4643829f052e0f24009803f0016000c13a810b008e020c07c808b0119003600d8007003a0c545d7800f0056000400684b5004e321a006c01b000e0834018801d062a00ac1ef800f1052000418985e50c6e00340008026801b0eec0ef8abd0015000600d8011041a001c00280110056007400d831507be20a400684e700620c4c2f28637000211f422f800b11aa01f400d8005002220a400683cb11aa0a5c00b40018022006c00e8315175e001c01584b5190e00c41ef83130bca18dc273800106ae2b6c02c800a803b002400d8023002220a400e8021016a0b0c06784f1003d008601180cf105201f40c98d6b05ae1454160801f869a0e440bd401d80360454011400b800e002a00dc0071312006c0d8811500420074616401b948e26240038115003e00845f8844719de30b40128011083a0954669801b017d0086011898907de34f40e880070052008c010876303322e3c6148085015e3062014c0230042001c0d88df5178200440158025171e30a41f083130bd21594003898903a2021414e8c1880430084011c011001d008623f801d9bea02dc002835101aa119c26080910986131c00e401b800a001c03980750fee10dc3f9400f800e006c5e5820d00560c3c2f48565001e083400383bb00622ebc02482db18bd006e00783bb041a208c13a8007005607fc722807f04a62f9c02e8314801f00241ab8007005604c418a84ed041a00c46c385e50c3e18dc414800500b2006c0108073001e1fda010c065073d006e01b8bca801f2ebc414832f00de0d3c2178ef9068a024c2b1400b98b207fc5f340058036002c0088005001a0084007802309ba06ac025849515da00a41bb89b3105a2aec4d2402990da2284059889e80470264010c01b00160044002800d000e0b2404e804b092a00840118e8515823d141a88335067e00a40268377105a23b44c982df023a2694040805f01ee023a014c8a310da228444b85b1113d008e2868007065e2fac5f38db7105206c45e081c3008900862a4801106a60034055801106ae3b74037401b800a006c3f188a3000e002c45080290102226a00dc00b001a001c5f88e851e8a0d5c0038009003d002e00880050016006c247802080170034002800b001a001401183770036122c02540238fc601cc4364021800e00ac006802d086a01b45d78ceb00661d8c65f8cd3185a027c0cb401b813a0034002806d002202ac4148baf092a0cbc1a7833f1639002e0f8882c800b000400d802115820fd4699800b09fe00cc27c8503065e002408c8023000a091c02040238bee05ac23380951d910086003801b004202dc01980090779008612382510066316200dc00d0036294c709800100220d340d88829012a01ba00dc021000e02141ab801b06ae122c745835707ea34cc0058ac101c21efc27f8119090e04f2010c0090001006e01983d5184900061a7800106ae006c6b8817d000e025c043401b8002006c0108a7d03360f0c3b18007010d00860088dbb001a001c02a82b50156021a00dc021013a006a010c00100223ab41978097033601ac2a480b500ce2c74162401b80360cbc6dd800d0b5a0ad452980cb05550006008802f068a0d1c1a98549016a00040038357004200e42d7400186a6152405a84db00b636ec0178345001a001c1ab8021004616bc0ca89bf000203ac192808880470d4c2a480b5025a136c02d8dbb1d5a00bc1a28347001a0d5c01085af137e00f40318023036d018e1af80d100c6061201ecdab01720d7a01cc9bf016a00340be83cb1b660a6c6d5402f89b6390c1c880b502b615246b5801b06a5008626d80210726016c274854906a500861ab80210cee003471d803906fe139c304842f00d236dc06b8107010e1e3c00980950592347400d833f01861794062809b0c3e03341cf81c1011201cc01740218072136c01e8db30ec629b446783c106ca1524009805b072201a41a3802080eb0044015405d87962c6202cc17d10520f2c05a80171b060a5414c8052805733b466e8bad19ae00ac02c8cf507ca0c4c2f485650bbe154402182f301e603f416d8c31199a26c403a80ad01522bcc414833900ee093a02cc043005600246668ced02020b6c179855d0aca0edc2a885e91ce217741ad8c31069a33a201ac0090001009e01a82d8802b0d4423384131bbd003e00a89a3001e23ac4ce80270732266c02c89971056267c00382b8804f267c4ce8541132e00444158081004e0c6c197806d000e017200ac00f11d620ac4cf89970102110c114400f80f6267400689a31056062444c8183132e267c22180a1002a003c4cc837300f23c12050c99d001a268c41581891132060c4cb899f088603fa03dc04b133e265c221800d1346062444c899d1dda01e6314863f060101660368011133a0314025805911d6096c7058ca511323b944cc405980e620aa02bc0cf00b10136079804c806f2f9c0f78bf2806b00240678356805300dc03d401181420354008843b003610f4003803501420d3c205867709ce01e479a845b010e03bc02b84810c96179c1858c5d198e00a45d44035814203540bb4011800e0cb40c380a3014200442a685a900360fac7a1835714da075c091803500ae012c25a80ee8147104c050c01b000101f62a48d8a80a3) (q (ReplayFast.packedGroup 2 0x402b8e9f00220364084803b000e00ac0018111009e010c18340039ae2000600d80010022003c028801d0036001c0158829062a0f7c106803100060c4c2f28637001a0eec0ef800b06720d3a006c0070006003400d820d006200745d7800f01e620a414f829705f6014c1e4804b002600fc00c8071008e) (ReplayFast.packedGroup 1 0x180011dba0d5c001800500023b7400a80348007001c00180090229001e1ab80038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21311 : (runProg 6 (evenMask 217) (s21311,get4 s21311 0) p21311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h86 h88 h90 h94 h100 h102 h104 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21311 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4765 u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5857 u112 112) u120 120),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6981,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3686⟩,⟨⟨(R u15 Z309 15),(R Z4926 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,Z6122,Z1395,Z1395⟩,⟨(R Z2990 u42 42),(R (R Z7283 u108 108) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z3978 u72 72)⟩,⟨⟨Z585,Z5192,Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u94 Z3218 94),(R Z7626 u108 108),(R u94 Z3218 94),(R u94 Z3218 94)⟩,Z4188⟩,⟨⟨(R u15 Z762 15),(R (R Z5503 u112 112) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2300,(R Z6716 u68 68),Z2300,Z2300⟩,Z3437,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4809 u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1191,(R Z5964 u68 68),Z1191,Z1191⟩,⟨(R u113 Z2731 113),Z7080,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3756⟩,⟨⟨(R u1 Z415 1),(R (R Z4975 u90 90) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1438,(R Z6180 u88 88),Z1438,Z1438⟩,⟨(R u127 Z3049 127),(R (R Z7402 u88 88) u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u15 Z630 15),(R Z5241 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1896 u38 38),(R Z6416 u99 99),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3254 127),(R Z4248 u20 20)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5540 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6779 u68 68) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3505,(R (R Z4636 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4847 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1286 u90 90),(R Z6024 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2806,(R Z7166 u108 108),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R Z483 u42 42),Z5042,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1481 94),Z6230,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z3097 u52 52),(R (R Z7497 u88 88) u110 110),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4054 u20 20)⟩,⟨⟨Z702,(R (R (R Z5289 u20 20) u103 103) u120 120),Z702,Z702⟩,⟨(R u106 Z2112 106),(R Z6480 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3272 63),Z4361⟩,⟨⟨Z951,(R (R Z5628 u103 103) u112 112),Z951,Z951⟩,⟨(R u113 Z2526 113),(R Z6887 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579,Z4702⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4899 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z6072,Z1361,Z1361⟩,⟨(R u49 Z2932 49),(R Z7207 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u79 Z543 79),(R Z5071 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7541 u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4110 u120 120)⟩,⟨⟨(R u79 Z745 79),(R (R Z5427 u90 90) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2198,(R Z6600 u99 99),Z2198,Z2198⟩,Z3355,(R Z4415 u90 90)⟩,⟨⟨Z1069,(R Z5730 u103 103),Z1069,Z1069⟩,⟨(R u49 Z2547 49),(R Z6941 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3633,(R Z4736 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4773 u20 20) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5864 u112 112),Z1167,Z1167⟩,⟨(R u116 Z2682 116),Z7036,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3704⟩,⟨⟨(R u79 Z340 79),(R (R Z4933 u20 20) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,(R Z6136 u99 99),Z1401,Z1401⟩,⟨Z3002,Z7292,Z3002,Z3002⟩,(R (R Z3984 u20 20) u72 72)⟩,⟨⟨Z591,(R (R Z5222 u20 20) u90 90),Z591,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3233 63),Z7676,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4202 u20 20)⟩,⟨⟨(R u15 Z766 15),(R Z5507 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2318,(R (R Z6726 u68 68) u108 108),Z2318,Z2318⟩,Z3456,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4813 u72 72) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1198 22),(R (R Z5974 u68 68) u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u113 Z2739 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3761⟩,⟨⟨(R u65 Z440 65),(R Z4988 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u90 90),Z6188,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 Z3057 127),Z7411,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z658 79),(R Z5246 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6432 u108 108),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3258 127),Z4318⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5573 u90 90) u112 112),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3540,(R Z4646 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4855 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1292,Z6034,Z1292,Z1292⟩,⟨(R u127 Z2847 127),Z7186,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨(R u106 Z489 106),(R Z5047 u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u94 Z1530 94),Z6244,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z3112 116),(R (R Z7507 u88 88) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4068 u90 90)⟩,⟨⟨(R u94 Z709 94),(R Z5301 u20 20),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2121,(R Z6540 u98 98),Z2121,Z2121⟩,(R u127 Z3294 127),Z4366⟩,⟨⟨Z966,(R Z5648 u112 112),Z966,Z966⟩,⟨(R u113 Z2530 113),Z6902,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3594,(R (R Z4710 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4903 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z6088 u110 110),Z1370,Z1370⟩,⟨(R u113 Z2947 113),(R Z7214 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3877⟩,⟨⟨(R u79 Z551 79),(R Z5102 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6302,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3185,(R Z7555 u88 88),Z3185,Z3185⟩,Z4118⟩,⟨⟨(R u79 Z749 79),(R Z5440 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6624,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3392,Z4448⟩,⟨⟨(R Z1074 u86 86),Z5745,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u49 Z2551 49),(R Z6947 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3641,(R Z4740 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1176 u88 88),(R (R Z5870 u112 112) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7041,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3722⟩,⟨⟨Z359,(R Z4963 u120 120),Z359,Z359⟩,⟨Z1410,Z6162,Z1410,Z1410⟩,⟨(R Z3013 u90 90),(R (R Z7311 u88 88) u99 99),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5229 u20 20) u90 90),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6388 u88 88) u110 110),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z7759 u98 98) u108 108) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4224 u20 20) u103 103)⟩,⟨⟨(R u79 Z787 79),(R Z5519 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2344 u110 110),(R Z6736 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3464,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4824 u72 72) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5982 u68 68),Z1236,Z1236⟩,⟨Z2750,(R Z7093 u88 88),Z2750,Z2750⟩,Z3765⟩,⟨⟨(R u65 Z449 65),(R Z5004 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z6204,Z1466,Z1466⟩,⟨Z3068,(R Z7481 u108 108),Z3068,Z3068⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z680,(R (R Z5260 u20 20) u103 103),Z680,Z680⟩,⟨(R Z2001 u40 40),Z6448,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3263 127),(R Z4340 u103 103)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5579 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2477,(R Z6806 u68 68),Z2477,Z2477⟩,Z3553,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4881 u72 72) u103 103),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1302,(R Z6046 u88 88),Z1302,Z1302⟩,⟨(R Z2881 u52 52),(R Z7193 u99 99),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3858⟩,⟨⟨(R u106 Z500 106),(R (R Z5051 u112 112) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z6256 u98 98),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u63 Z3127 63),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4076⟩,⟨⟨(R u15 Z727 15),(R Z5305 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z6562 u98 98),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,Z3318,(R Z4402 u90 90)⟩,⟨⟨(R u116 Z1000 116),(R Z5685 u103 103),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u113 Z2534 113),(R Z6912 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3614,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u22 Z259 22),Z4916,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1381,Z6102,Z1381,Z1381⟩,⟨(R u113 Z2956 113),(R Z7233 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩,⟨⟨Z562,(R Z5113 u90 90),Z562,Z562⟩,⟨(R Z1628 u30 30),(R Z6316 u99 99),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z3200 u30 30),(R (R Z7562 u88 88) u110 110),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4134 u90 90)⟩,⟨⟨(R u79 Z753 79),Z5452,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2248,Z6668,Z2248,Z2248⟩,Z3399,(R Z4460 u120 120)⟩,⟨⟨(R u22 Z1080 22),(R (R Z5824 u103 103) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u113 Z2572 113),(R (R Z6954 u88 88) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3649,(R (R Z4747 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4800 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1184 22),(R Z5956 u68 68),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u49 Z2706 49),(R Z7054 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩,⟨⟨(R Z378 u40 40),(R Z4968 u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,⟨(R u63 Z3036 63),Z7341,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4004 u72 72)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z5233 u20 20) u90 90),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1789 u36 36),Z6402,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3250 127),(R (R Z4240 u20 20) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5536 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2352,(R Z6752 u68 68),Z2352,Z2352⟩,Z3493,Z4546⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4836 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1274,(R (R Z5996 u68 68) u99 99),Z1274,Z1274⟩,⟨(R Z2774 u38 38),Z7105,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3826⟩,⟨⟨Z471,Z5010,Z471,Z471⟩,⟨(R Z1471 u30 30),(R Z6216 u108 108),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z3093 u52 52),(R (R Z7491 u88 88) u98 98),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4044 u72 72)⟩,⟨⟨(R Z692 u30 30),(R (R Z5265 u20 20) u120 120),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2104 u42 42),Z6464,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3268 63),(R Z4354 u112 112)⟩,⟨⟨(R Z941 u20 20),(R (R Z5584 u90 90) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 Z2511 49),(R Z6828 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3572,Z4692⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4894 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1309 u30 30),Z6056,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2885 u40 40) u52 52),(R Z7202 u88 88),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3862⟩,⟨⟨(R u15 Z518 15),(R (R Z5059 u20 20) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z6276 u108 108),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u127 Z3152 127),(R (R Z7530 u88 88) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4098⟩,⟨⟨(R u15 Z741 15),(R (R Z5310 u20 20) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2189,(R (R Z6582 u99 99) u108 108),Z2189,Z2189⟩,Z3327,(R (R Z4410 u90 90) u120 120)⟩,⟨⟨Z1023,(R Z5703 u112 112),Z1023,Z1023⟩,⟨(R u113 Z2538 113),(R Z6932 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3618,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4920,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1390,Z6110,Z1390,Z1390⟩,⟨Z2978,(R Z7255 u98 98),Z2978,Z2978⟩,Z3885⟩,⟨⟨Z577,Z5185,Z577,Z577⟩,⟨(R u94 Z1644 94),Z6348,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u94 Z3210 94),Z7576,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4174 u112 112)⟩,⟨⟨Z758,Z5462,Z758,Z758⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6696 u110 110),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3420,(R Z4482 u103 103)⟩,⟨⟨(R u22 Z1088 22),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u49 Z2608 49),Z6959,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3668,(R (R Z4751 u20 20) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4766 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1129,(R Z5858 u112 112),Z1129,Z1129⟩,⟨(R u113 Z2633 113),(R (R Z6996 u98 98) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3688⟩,⟨⟨(R u15 Z315 15),(R (R Z4929 u20 20) u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,Z6124,Z1397,Z1397⟩,⟨Z2992,(R Z7285 u108 108),Z2992,Z2992⟩,(R (R Z3981 u20 20) u72 72)⟩,⟨⟨Z586,(R Z5209 u20 20),Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6362 u88 88) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u94 Z3221 94),Z7632,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4194 u20 20)⟩,⟨⟨(R u15 Z763 15),(R Z5504 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2303,(R (R Z6717 u68 68) u88 88),Z2303,Z2303⟩,Z3451,Z4506⟩⟩,⟨⟨⟨Z35,(R (R Z4810 u72 72) u120 120),Z35,Z35⟩,⟨Z1192,(R Z5966 u68 68),Z1192,Z1192⟩,⟨(R u113 Z2732 113),Z7081,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3758⟩,⟨⟨(R u1 Z426 1),(R (R Z4976 u90 90) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1439,Z6182,Z1439,Z1439⟩,⟨(R u127 Z3050 127),(R (R Z7406 u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u15 Z634 15),(R (R Z5243 u20 20) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1905 102),Z6420,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3255 127),(R Z4250 u20 20)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5541 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6791 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3506,(R (R Z4638 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4851 u72 72) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,(R Z6026 u68 68),Z1287,Z1287⟩,⟨(R u63 Z2814 63),Z7172,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3831⟩,⟨⟨(R Z484 u42 42),(R Z5043 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1482 94),Z6232,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u116 Z3099 116),(R Z7499 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4056 u20 20)⟩,⟨⟨(R u94 Z703 94),(R (R Z5291 u20 20) u103 103),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u106 Z2113 106),Z6488,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3273 63),Z4362⟩,⟨⟨Z960,(R Z5640 u120 120),Z960,Z960⟩,⟨(R u113 Z2527 113),Z6889,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589,Z4703⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4900 u72 72) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z6080,Z1364,Z1364⟩,⟨(R u113 Z2940 113),(R (R Z7210 u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩,⟨⟨(R u79 Z544 79),(R Z5094 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6294 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7544 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u79 Z746 79),(R (R Z5428 u90 90) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,Z3357,(R Z4416 u90 90)⟩,⟨⟨(R Z1070 u86 86),(R Z5739 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u49 Z2548 49),Z6944,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3635,(R (R Z4737 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4776 u20 20) u72 72) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z5866 u120 120),Z1168,Z1168⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7038,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3706⟩,⟨⟨(R u79 Z343 79),(R (R Z4934 u20 20) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R Z6150 u108 108),Z1404,Z1404⟩,⟨(R u106 Z3003 106),(R Z7293 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z3990 u72 72)⟩,⟨⟨Z594,(R (R Z5223 u20 20) u90 90),Z594,Z594⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6378 u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3234 63),(R Z7680 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4210 u20 20)⟩,⟨⟨(R u15 Z767 15),Z5508,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2339,(R Z6729 u68 68),Z2339,Z2339⟩,Z3458,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4815 u72 72) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,(R (R Z5976 u68 68) u88 88),Z1202,Z1202⟩,⟨(R u113 Z2743 113),(R (R Z7086 u88 88) u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3762⟩,⟨⟨(R u65 Z441 65),Z4989,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1443 u90 90),(R Z6194 u98 98),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 Z3061 127),Z7432,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u79 Z659 79),(R Z5252 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6442,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3259 127),Z4322⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5575 u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6801 u68 68) u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3542,Z4676⟩⟩,⟨⟨⟨Z146,(R (R Z4856 u72 72) u120 120),Z146,Z146⟩,⟨Z1296,Z6036,Z1296,Z1296⟩,⟨(R u127 Z2850 127),(R Z7188 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3848⟩,⟨⟨(R u106 Z492 106),(R Z5048 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u94 Z1536 94),Z6246,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z3115 116),(R (R Z7508 u88 88) u110 110),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4070⟩,⟨⟨(R u94 Z711 94),(R Z5302 u20 20),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2135,(R Z6548 u98 98),Z2135,Z2135⟩,(R u127 Z3297 127),(R Z4374 u90 90)⟩,⟨⟨Z967,(R Z5650 u120 120),Z967,Z967⟩,⟨(R u113 Z2531 113),(R Z6903 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3595,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨Z244,(R Z4904 u20 20),Z244,Z244⟩,⟨Z1371,Z6096,Z1371,Z1371⟩,⟨(R u113 Z2952 113),Z7215,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩,⟨⟨(R u79 Z555 79),(R Z5104 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6304,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3188,(R (R (R Z7557 u88 88) u108 108) u110 110),Z3188,Z3188⟩,(R Z4122 u20 20)⟩,⟨⟨(R u79 Z750 79),Z5441,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6628,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3393,(R Z4454 u112 112)⟩,⟨⟨Z1075,(R (R Z5747 u112 112) u120 120),Z1075,Z1075⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6949 u88 88) u98 98),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3642,(R (R Z4743 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4782 u20 20) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1177 u88 88),(R Z5871 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7048 u108 108),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3726⟩,⟨⟨Z364,Z4964,Z364,Z364⟩,⟨Z1413,Z6166,Z1413,Z1413⟩,⟨Z3018,(R Z7318 u88 88),Z3018,Z3018⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z614 u108 108),(R (R Z5230 u20 20) u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6394 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R (R Z7761 u98 98) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4230 u20 20)⟩,⟨⟨(R u79 Z790 79),(R (R Z5528 u90 90) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2345 u110 110),(R Z6746 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3465,(R Z4540 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4827 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1242,(R Z5984 u68 68),Z1242,Z1242⟩,⟨Z2753,(R Z7094 u88 88),Z2753,Z2753⟩,Z3773⟩,⟨⟨(R u65 Z450 65),Z5006,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),Z6210,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z3071,(R Z7482 u108 108),Z3071,Z3071⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z682,(R Z5262 u20 20),Z682,Z682⟩,⟨(R Z2002 u40 40),(R Z6454 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3265 63),Z4346⟩,⟨⟨Z917,(R (R (R Z5581 u90 90) u112 112) u120 120),Z917,Z917⟩,⟨(R Z2478 u40 40),(R (R Z6813 u68 68) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3560,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4890 u72 72) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1303,Z6050,Z1303,Z1303⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z7197 u108 108),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3859⟩,⟨⟨(R u106 Z503 106),(R Z5052 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6260 u99 99),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u63 Z3128 63),(R (R (R Z7526 u88 88) u98 98) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4078⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6564 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3320,(R Z4404 u90 90)⟩,⟨⟨(R u116 Z1005 116),Z5696,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u113 Z2535 113),(R Z6913 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3615,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4917 u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1382,Z6104,Z1382,Z1382⟩,⟨(R u113 Z2958 113),Z7236,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩,⟨⟨Z565,(R Z5124 u120 120),Z565,Z565⟩,⟨(R Z1629 u30 30),(R Z6330 u108 108),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z3201 u30 30),(R (R Z7563 u88 88) u110 110),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4158 u103 103)⟩,⟨⟨(R u79 Z754 79),Z5458,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2249,(R Z6682 u108 108),Z2249,Z2249⟩,Z3413,Z4462⟩,⟨⟨(R u22 Z1082 22),(R Z5826 u103 103),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u113 Z2574 113),(R (R Z6955 u88 88) u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3651,(R (R Z4748 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4801 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1185 22),(R Z5958 u68 68),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u49 Z2707 49),(R Z7068 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨Z406,(R (R Z4971 u90 90) u103 103),Z406,Z406⟩,⟨Z1428,Z6174,Z1428,Z1428⟩,⟨(R u63 Z3037 63),(R Z7398 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4005 u72 72)⟩,⟨⟨Z618,(R (R Z5234 u20 20) u90 90),Z618,Z618⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,(R u127 Z3251 127),(R (R Z4242 u20 20) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5537 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2358,(R (R Z6759 u68 68) u108 108),Z2358,Z2358⟩,Z3495,Z4548⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1282 u90 90),(R Z6008 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2787 102),Z7116,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3827⟩,⟨⟨Z473,(R Z5030 u103 103),Z473,Z473⟩,⟨(R u94 Z1478 94),(R Z6220 u110 110),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z3094,(R (R Z7492 u88 88) u99 99),Z3094,Z3094⟩,(R Z4046 u72 72)⟩,⟨⟨(R Z694 u30 30),(R Z5266 u20 20),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2107 u42 42),Z6472,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3269 63),(R Z4356 u112 112)⟩,⟨⟨Z948,(R Z5586 u90 90),Z948,Z948⟩,⟨(R u49 Z2515 49),(R (R (R Z6843 u68 68) u98 98) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3574,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4895 u72 72) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1311 u30 30),(R Z6062 u98 98),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2912,(R Z7203 u88 88),Z2912,Z2912⟩,Z3863⟩,⟨⟨(R u15 Z519 15),(R Z5062 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1553,Z6286,Z1553,Z1553⟩,⟨(R u127 Z3153 127),(R (R (R Z7534 u88 88) u99 99) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4100⟩,⟨⟨(R u79 Z742 79),(R (R Z5311 u20 20) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2191,(R (R Z6584 u99 99) u108 108),Z2191,Z2191⟩,Z3328,(R (R Z4412 u90 90) u120 120)⟩,⟨⟨(R u22 Z1025 22),(R Z5705 u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u113 Z2540 113),Z6933,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3619,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4923 u20 20) u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1392,(R Z6114 u88 88),Z1392,Z1392⟩,⟨Z2980,(R Z7256 u98 98),Z2980,Z2980⟩,Z3886⟩,⟨⟨Z579,(R (R Z5187 u112 112) u120 120),Z579,Z579⟩,⟨(R u94 Z1645 94),(R Z6350 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u94 Z3212 94),Z7577,(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z759 15),(R Z5486 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6712,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3432,Z4492⟩,⟨⟨(R u22 Z1089 22),(R (R Z5833 u103 103) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u49 Z2610 49),Z6969,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680,(R Z4753 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4769 u20 20) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1153,(R Z5860 u120 120),Z1153,Z1153⟩,⟨(R u113 Z2635 113),(R Z7029 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3697⟩,⟨⟨(R u15 Z318 15),(R Z4931 u20 20),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1398,(R Z6130 u98 98),Z1398,Z1398⟩,⟨(R u106 Z2994 106),(R Z7286 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R (R Z3982 u20 20) u72 72)⟩,⟨⟨Z588,(R (R Z5219 u20 20) u120 120),Z588,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6364 u88 88) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3224 u110 110),(R Z7650 u98 98),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4196 u20 20)⟩,⟨⟨(R u15 Z764 15),(R Z5505 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2304,(R Z6719 u68 68),Z2304,Z2304⟩,Z3452,Z4508⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4811 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1196 22),(R Z5968 u68 68),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u113 Z2733 113),(R Z7082 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3759⟩,⟨⟨(R u65 Z434 65),(R Z4977 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z6184,Z1440,Z1440⟩,⟨(R u127 Z3051 127),(R Z7409 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u79 Z647 79),(R (R Z5244 u20 20) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1906 102),Z6428,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3256 127),(R Z4252 u20 20)⟩,⟨⟨Z864,(R (R (R Z5562 u90 90) u103 103) u112 112),Z864,Z864⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6793 u68 68) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3528,(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4853 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1290,(R Z6028 u68 68),Z1290,Z1290⟩,⟨(R u63 Z2815 63),(R Z7174 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩,⟨⟨(R Z485 u42 42),(R Z5044 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1499,(R Z6238 u88 88),Z1499,Z1499⟩,⟨(R u116 Z3106 116),(R Z7500 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4062⟩,⟨⟨(R u94 Z705 94),(R (R Z5299 u20 20) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u106 Z2115 106),Z6492,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3274 63),Z4363⟩,⟨⟨Z964,Z5645,Z964,Z964⟩,⟨(R u113 Z2528 113),(R Z6896 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591,Z4704⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4901 u72 72) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z6082 u108 108),Z1366,Z1366⟩,⟨(R u113 Z2943 113),(R (R Z7211 u88 88) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨(R u79 Z545 79),(R Z5098 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6298,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z3166 127),(R Z7545 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4114⟩,⟨⟨(R u79 Z747 79),(R Z5429 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2212,(R Z6610 u108 108),Z2212,Z2212⟩,Z3359,(R Z4420 u90 90)⟩,⟨⟨(R Z1071 u86 86),(R Z5740 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u49 Z2549 49),Z6945,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3637,(R Z4738 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4778 u20 20) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,Z5868,Z1171,Z1171⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7039 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3716⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4935 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,(R Z6152 u108 108),Z1406,Z1406⟩,⟨(R u106 Z3005 106),(R Z7307 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z3992 u72 72)⟩,⟨⟨Z603,(R (R Z5224 u20 20) u90 90),Z603,Z603⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6381 u88 88) u108 108),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z7683 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4212 u20 20)⟩,⟨⟨(R u15 Z768 15),(R Z5510 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2342 u110 110),(R Z6731 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3460,Z4530⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1207 u20 20),(R Z5978 u68 68),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u113 Z2744 113),(R (R Z7090 u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3763⟩,⟨⟨(R u65 Z446 65),(R Z4999 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1444 u90 90),(R Z6196 u98 98),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 Z3062 127),Z7433,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z660 79),(R (R Z5254 u20 20) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6444,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3260 127),Z4326⟩,⟨⟨(R Z913 u86 86),(R (R Z5577 u90 90) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6804 u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3543,(R Z4678 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4857 u72 72),Z152,Z152⟩,⟨Z1297,Z6038,Z1297,Z1297⟩,⟨(R (R Z2855 u103 103) u120 120),Z7190,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3854⟩,⟨⟨Z496,Z5049,Z496,Z496⟩,⟨(R u94 Z1542 94),Z6248,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z3120 u108 108),(R Z7510 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4072⟩,⟨⟨(R u94 Z714 94),(R (R Z5303 u20 20) u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u106 Z2172 106),(R (R Z6552 u98 98) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R Z3316 u112 112) u120 120),(R Z4378 u90 90)⟩,⟨⟨Z969,(R Z5651 u120 120),Z969,Z969⟩,⟨(R u113 Z2532 113),Z6905,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3596,(R Z4714 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4907 u90 90),Z247,Z247⟩,⟨Z1375,Z6098,Z1375,Z1375⟩,⟨(R u113 Z2953 113),(R Z7222 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩,⟨⟨(R u79 Z556 79),(R (R Z5111 u90 90) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z6310 u98 98),Z1606,Z1606⟩,⟨Z3194,(R (R Z7559 u88 88) u108 108),Z3194,Z3194⟩,(R Z4124 u20 20)⟩,⟨⟨(R u79 Z751 79),(R Z5450 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2238 u108 108),(R Z6654 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3395,(R Z4456 u112 112)⟩,⟨⟨(R u22 Z1077 22),(R Z5748 u112 112),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6951 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3644,(R Z4745 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4783 u20 20) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1179 u88 88),(R Z5872 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7051,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3729⟩,⟨⟨Z365,(R Z4966 u90 90),Z365,Z365⟩,⟨Z1425,Z6168,Z1425,Z1425⟩,⟨(R u63 Z3024 63),(R Z7319 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4000 u72 72)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R (R Z5231 u20 20) u90 90) u112 112),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1782,(R Z6398 u88 88),Z1782,Z1782⟩,⟨(R u127 Z3248 127),(R Z7768 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4236 u20 20)⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5530 u90 90),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2347,(R Z6749 u68 68),Z2347,Z2347⟩,Z3467,(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4834 u72 72) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R (R Z5990 u68 68) u98 98),Z1259,Z1259⟩,⟨(R u22 Z2766 22),Z7095,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3813⟩,⟨⟨(R u65 Z452 65),(R Z5008 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),Z6212,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z3087,Z7488,Z3087,Z3087⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z686,(R Z5263 u20 20),Z686,Z686⟩,⟨Z2083,(R Z6456 u98 98),Z2083,Z2083⟩,(R u63 Z3266 63),Z4348⟩,⟨⟨Z937,(R (R Z5582 u90 90) u112 112),Z937,Z937⟩,⟨(R Z2479 u40 40),(R Z6816 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3564,Z4686⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4891 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1304,Z6052,Z1304,Z1304⟩,⟨(R Z2883 u40 40),Z7200,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3860⟩,⟨⟨(R Z506 u90 90),(R Z5053 u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6264,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u63 Z3140 63),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4080⟩,⟨⟨(R u15 Z731 15),(R (R Z5308 u20 20) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z6566 u98 98),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,Z3324,(R (R Z4406 u90 90) u112 112)⟩,⟨⟨(R u116 Z1011 116),Z5700,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u113 Z2536 113),Z6915,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3616,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4918 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1388,Z6106,Z1388,Z1388⟩,⟨Z2961,Z7237,Z2961,Z2961⟩,Z3883⟩,⟨⟨Z569,(R Z5170 u103 103),Z569,Z569⟩,⟨(R Z1630 u30 30),(R Z6332 u108 108),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z3203 u30 30),(R Z7566 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4168⟩,⟨⟨(R u79 Z755 79),Z5459,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2252,(R Z6684 u108 108),Z2252,Z2252⟩,Z3417,Z4464⟩,⟨⟨(R u22 Z1083 22),(R (R Z5828 u103 103) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u113 Z2576 113),(R Z6957 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3661,(R Z4749 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4802 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1186 22),(R Z5960 u68 68),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u49 Z2719 49),Z7069,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3742⟩,⟨⟨(R u1 Z408 1),(R Z4973 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1430,Z6176,Z1430,Z1430⟩,⟨Z3042,(R Z7399 u88 88),Z3042,Z3042⟩,(R Z4006 u72 72)⟩,⟨⟨(R u15 Z621 15),(R Z5236 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1891,(R Z6410 u98 98),Z1891,Z1891⟩,(R u127 Z3252 127),(R (R Z4244 u20 20) u120 120)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5538 u90 90) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2364,(R Z6762 u68 68),Z2364,Z2364⟩,Z3496,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4845 u72 72) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1283 u90 90),(R (R Z6012 u68 68) u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2796 102),(R (R Z7132 u98 98) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3828⟩,⟨⟨(R Z481 u42 42),(R (R Z5033 u103 103) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 Z1479 94),Z6226,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z3095 u52 52),(R Z7493 u88 88),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4048 u72 72)⟩,⟨⟨(R Z695 u30 30),(R Z5267 u20 20),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2108 u42 42),(R Z6474 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3270 63),(R Z4358 u120 120)⟩,⟨⟨Z949,(R Z5605 u120 120),Z949,Z949⟩,⟨(R u49 Z2524 49),(R (R Z6876 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4896 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z6064 u98 98),Z1341,Z1341⟩,⟨(R u49 Z2920 49),(R (R Z7205 u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨(R u15 Z531 15),(R Z5067 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6288,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7537 u88 88) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4106 u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z5312 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2192,(R (R Z6588 u99 99) u110 110),Z2192,Z2192⟩,Z3351,(R Z4413 u90 90)⟩,⟨⟨Z1063,(R Z5726 u103 103),Z1063,Z1063⟩,⟨Z2541,Z6934,Z2541,Z2541⟩,Z3620,(R Z4733 u72 72)⟩⟩,⟨⟨⟨Z300,(R Z4924 u20 20),Z300,Z300⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,⟨(R Z2986 u42 42),(R Z7263 u99 99),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z3974 u72 72)⟩,⟨⟨Z580,(R Z5188 u112 112),Z580,Z580⟩,⟨(R Z1657 u88 88),(R Z6352 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z3214,(R (R Z7592 u98 98) u108 108),Z3214,Z3214⟩,(R Z4178 u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z5496 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6713 u68 68),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3433,(R Z4498 u112 112)⟩,⟨⟨(R u22 Z1092 22),(R (R Z5834 u103 103) u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6977 u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3683,(R Z4757 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4770 u20 20) u72 72) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R (R Z5863 u112 112) u120 120),Z1154,Z1154⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7030 u108 108),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3703⟩,⟨⟨(R u15 Z320 15),(R Z4932 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,(R Z6132 u98 98),Z1400,Z1400⟩,⟨(R u106 Z2997 106),(R Z7288 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z3983 u20 20) u72 72)⟩,⟨⟨Z590,(R Z5220 u20 20),Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6370 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3232 63),Z7665,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4198 u20 20) u90 90)⟩,⟨⟨(R u15 Z765 15),(R Z5506 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2312,(R (R Z6721 u68 68) u98 98),Z2312,Z2312⟩,Z3454,Z4512⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4812 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1197 22),(R Z5972 u68 68),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u113 Z2738 113),(R Z7083 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3760⟩,⟨⟨(R u65 Z437 65),Z4980,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1441 u90 90),Z6186,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u127 Z3056 127),(R Z7410 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u79 Z648 79),(R Z5245 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1923 u103 103),(R Z6430 u108 108),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 Z3257 127),(R Z4314 u90 90)⟩,⟨⟨(R Z888 u20 20),(R (R Z5564 u90 90) u103 103),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6794 u68 68) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4854 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1291,Z6030,Z1291,Z1291⟩,⟨(R u63 Z2826 63),(R Z7183 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨Z486,Z5046,Z486,Z486⟩,⟨(R u94 Z1529 94),Z6242,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u116 Z3108 116),(R (R Z7502 u88 88) u98 98),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R Z4066 u90 90)⟩,⟨⟨Z708,(R (R Z5300 u20 20) u120 120),Z708,Z708⟩,⟨(R u106 Z2116 106),(R (R Z6536 u98 98) u99 99),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3291 127),Z4364⟩,⟨⟨Z965,(R (R Z5647 u112 112) u120 120),Z965,Z965⟩,⟨(R u113 Z2529 113),Z6899,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3593,Z4708⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4902 u72 72) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z6084 u108 108),Z1369,Z1369⟩,⟨(R u113 Z2946 113),(R Z7213 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨(R u79 Z550 79),(R Z5099 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6300,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3177,(R (R Z7552 u88 88) u108 108),Z3177,Z3177⟩,Z4116⟩,⟨⟨(R u79 Z748 79),(R Z5439 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2214,(R Z6612 u108 108),Z2214,Z2214⟩,Z3373,Z4446⟩,⟨⟨(R Z1072 u86 86),Z5741,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u49 Z2550 49),(R Z6946 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3639,(R Z4739 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4780 u20 20) u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,(R (R Z5869 u112 112) u120 120),Z1174,Z1174⟩,⟨(R u116 Z2688 116),Z7040,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3719⟩,⟨⟨Z356,(R Z4936 u20 20),Z356,Z356⟩,⟨Z1407,(R Z6156 u110 110),Z1407,Z1407⟩,⟨(R u106 Z3008 106),(R (R Z7310 u88 88) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R Z612 u68 68),(R (R (R Z5227 u20 20) u90 90) u103 103),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6383 u88 88) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z3238 63),Z7687,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4222 u20 20) u103 103)⟩,⟨⟨(R u79 Z785 79),(R (R Z5518 u90 90) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2343 u110 110),(R (R Z6734 u68 68) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3463,Z4532⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5980 u68 68),Z1235,Z1235⟩,⟨(R u113 Z2745 113),(R (R Z7091 u88 88) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3764⟩,⟨⟨(R u65 Z447 65),Z5000,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1446 u90 90),(R Z6200 u99 99),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u127 Z3063 127),(R (R Z7448 u98 98) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z671,(R Z5256 u20 20),Z671,Z671⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6446,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,(R u127 Z3261 127),(R Z4338 u103 103)⟩,⟨⟨(R Z914 u90 90),(R (R Z5578 u90 90) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2475 u40 40),(R (R Z6805 u68 68) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3550,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1298,Z6044,Z1298,Z1298⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z7192 u98 98),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3856⟩,⟨⟨(R u106 Z498 106),Z5050,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z6254 u98 98),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z3124,(R Z7511 u88 88),Z3124,Z3124⟩,Z4074⟩,⟨⟨(R Z719 u110 110),(R (R Z5304 u20 20) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R Z6556 u98 98) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,Z3317,(R Z4400 u90 90)⟩,⟨⟨Z998,(R (R Z5683 u103 103) u112 112),Z998,Z998⟩,⟨(R u113 Z2533 113),(R Z6907 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3613,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u22 Z250 22),Z4915,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1377,Z6100,Z1377,Z1377⟩,⟨(R u113 Z2955 113),Z7225,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩,⟨⟨(R u79 Z557 79),(R (R Z5112 u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u30 30),(R Z6312 u98 98),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z3199 u30 30),(R (R Z7560 u88 88) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4130⟩,⟨⟨(R u79 Z752 79),(R Z5451 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6656 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3397,(R Z4458 u120 120)⟩,⟨⟨(R u22 Z1079 22),(R Z5750 u120 120),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6953 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3647,(R Z4746 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4799 u72 72) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R Z5935 u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2700,Z7052,Z2700,Z2700⟩,Z3732⟩,⟨⟨(R Z377 u40 40),(R Z4967 u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1426,Z6170,Z1426,Z1426⟩,⟨(R u63 Z3025 63),(R Z7327 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R (R Z5232 u20 20) u90 90) u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1783,(R Z6400 u88 88),Z1783,Z1783⟩,⟨(R u127 Z3249 127),(R Z7848 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4238 u20 20) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5534 u90 90) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2351,(R (R Z6750 u68 68) u88 88),Z2351,Z2351⟩,Z3489,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4835 u72 72) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1273,(R (R Z5992 u68 68) u98 98),Z1273,Z1273⟩,⟨(R u22 Z2768 22),(R Z7102 u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3823⟩,⟨⟨Z459,(R Z5009 u120 120),Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z6214 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z3092 u52 52),(R Z7489 u88 88),(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R Z4042 u72 72)⟩,⟨⟨Z689,(R (R Z5264 u20 20) u112 112),Z689,Z689⟩,⟨Z2096,(R Z6460 u99 99),Z2096,Z2096⟩,(R u63 Z3267 63),Z4350⟩,⟨⟨(R Z940 u20 20),(R (R Z5583 u90 90) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u49 Z2509 49),(R Z6827 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3566,Z4688⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4892 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,Z6054,Z1308,Z1308⟩,⟨(R (R Z2884 u40 40) u52 52),Z7201,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3861⟩,⟨⟨Z512,(R Z5054 u120 120),Z512,Z512⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6272,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u127 Z3151 127),(R (R Z7529 u88 88) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4092 u103 103)⟩,⟨⟨(R u15 Z732 15),(R (R Z5309 u20 20) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R Z6568 u98 98),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,Z3326,(R (R Z4408 u90 90) u112 112)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R (R Z5702 u112 112) u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u113 Z2537 113),Z6916,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3617,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4919,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1389,Z6108,Z1389,Z1389⟩,⟨Z2965,(R (R Z7252 u98 98) u108 108),Z2965,Z2965⟩,Z3884⟩,⟨⟨Z574,Z5181,Z574,Z574⟩,⟨Z1631,Z6344,Z1631,Z1631⟩,⟨Z3208,(R Z7574 u110 110),Z3208,Z3208⟩,Z4172⟩,⟨⟨(R u79 Z757 79),(R Z5461 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2261,(R Z6686 u108 108),Z2261,Z2261⟩,Z3418,Z4468⟩,⟨⟨(R u22 Z1086 22),(R Z5830 u103 103),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u49 Z2607 49),(R Z6958 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3663,(R Z4750 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4807 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,(R Z5962 u68 68),Z1190,Z1190⟩,⟨(R u113 Z2727 113),Z7070,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3746⟩,⟨⟨(R u1 Z414 1),(R Z4974 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1437,(R Z6178 u88 88),Z1437,Z1437⟩,⟨(R u127 Z3045 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u15 Z622 15),(R (R Z5239 u20 20) u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1894 u38 38),(R Z6412 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3253 127),(R Z4246 u20 20)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5539 u90 90) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6777 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3498,(R (R Z4634 u103 103) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4846 u72 72) u120 120),Z88,Z88⟩,⟨(R Z1285 u90 90),(R (R Z6016 u68 68) u110 110),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7165 u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3829⟩,⟨⟨(R Z482 u42 42),(R Z5034 u103 103),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1480 94),Z6228,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z3096 u52 52),(R (R Z7496 u88 88) u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z4050⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5288 u20 20) u103 103) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u106 Z2110 106),(R Z6476 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3271 63),(R Z4360 u120 120)⟩,⟨⟨Z950,Z5606,Z950,Z950⟩,⟨(R u113 Z2525 113),Z6884,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578,Z4701⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z6068 u99 99),Z1343,Z1343⟩,⟨(R u49 Z2921 49),(R (R Z7206 u88 88) u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨(R u79 Z539 79),(R (R Z5070 u20 20) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6290,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7538 u88 88) u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4108 u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z5418 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2197,(R Z6596 u99 99),Z2197,Z2197⟩,Z3352,(R Z4414 u90 90)⟩,⟨⟨Z1064,(R (R Z5729 u103 103) u120 120),Z1064,Z1064⟩,⟨(R u49 Z2546 49),(R Z6936 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3632,(R (R Z4734 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4925 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R Z2989 u42 42),(R Z7278 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z3976 u72 72)⟩,⟨⟨Z581,(R Z5190 u120 120),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u94 Z3216 94),(R Z7625 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4184⟩,⟨⟨(R u15 Z761 15),Z5501,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2295,(R Z6714 u68 68),Z2295,Z2295⟩,Z3434,(R Z4500 u112 112)⟩,⟨⟨(R u22 Z1095 22),(R (R Z5835 u103 103) u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6980,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3684,(R (R Z4764 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21311 ok21311)
