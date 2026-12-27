import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28325 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1098993765584617528) (lf 90117)) (node (lf 1400875) (lf 963856087935844376) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8043744292016778559552) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 129749620613200) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 981891930814890000) (lf 9002983994349209714758) (lf 10537279629)) (node (lf 16443138197) (lf 1117015860944044056) (lf 16443138197) (lf 16443138197)) (node (lf 66526963769429) (lf 105013293342740) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 990866690986672136) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 107214866645050) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 1008901980485435432) (lf 2072765) (lf 2072765)) (node (lf 1827023) (lf 972858889748545556) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7305793440084505690132) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 8855139796094808195088) (lf 778263) (lf 778263)) (node (lf 7046995977) (lf 981880382318870574) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 120952655151160) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 909830483788398640) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1044938474622943292) (lf 4630683653)) (node (lf 15906201741) (lf 864786790262095896) (lf 15906201741) (lf 15906201741)) (node (lf 51133264076883) (lf 1008919572671791182) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114419) (lf 1062970465587028060) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 131954482479128) (lf 1099005860212703312) (lf 13892706443)) (node (lf 1107989974220161174) (lf 783712102706954268) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16644833497) (lf 891817738707189768) (lf 16644833497) (lf 16644833497)) (node (lf 68727732019261) (lf 7748515291257270468616) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054144109948558278664) (lf 1008919579315667022) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 1080966172666970152) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 105014769418282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 7969939277134040809492) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 7895990169053459496976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 864791189650931766) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 891820484734795844) (lf 16175177963) (lf 16175177963)) (node (lf 3506491) (lf 972886377069330480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 909834882237677636) (lf 22541666230281)) (node (lf 855780147877691534) (lf 1135009369000722456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 9150666037728258162766) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 747672308155727880) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 107214866432040) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67624059232299) (lf 7896071240443822080028) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 9003001974662858768392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 131948912214056) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 107764957872176) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 8560136018197622521894) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 8265006115321614434320) (lf 15100813457) (lf 15100813457)) (node (lf 129757137682628) (lf 864793388674187322) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 1062957277017636932) (lf 16175194319) (lf 16175194319)) (node (lf 3424585) (lf 7305757427780161077298) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597722763) (lf 107215269134371) (lf 9003002007648207601732) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 117653516222488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 1135043453861691476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 882780298319101960) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161207443) (lf 107214061338670) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 1044912086343999500) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 972858889278455828) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 927820693310210064) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 819750795330633774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 97862910869554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 9002956957358282653738) (lf 3391773) (lf 3391773))) (node (node (lf 127005875298439) (lf 8265105194513416765456) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 8855419042361449857082) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 1098987168514752575) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539285) (lf 107757508788280) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 1062970465587003448) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 95660598951960) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 8265123235300205346880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 972892974609006674) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 1135014318145765392) (lf 1044946171204337738) (lf 1140973579)) (node (lf 2007189) (lf 783712100156768284) (lf 2007189) (lf 2007189)) (node (lf 66526426865689) (lf 107764958093380) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599019) (lf 7231970428395444469768) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659591) (lf 1135014320964337722) (lf 5838659591) (lf 5838659591)) (node (lf 516155) (lf 837769590141796392) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 1099000914557960212) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 7969876226739257507860) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 864770297587630096) (lf 1319055) (lf 1319055)) (node (lf 7047159817) (lf 1135002771931168814) (lf 7047159817) (lf 7047159817)) (node (lf 16846250187) (lf 882810542942093372) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 1044938474622779440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8117540273311982485564) (lf 4765048839)) (node (lf 15906349197) (lf 1116988373152940056) (lf 15906349197) (lf 15906349197)) (node (lf 51132995625029) (lf 8043744299713359953998) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 630578717843881992) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 878301993364799516) (lf 9003002015344788996178) (lf 1187857)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961290) (lf 105012487913480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 891787498379329544) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107194376) (lf 117660831105108) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 140750441922748) (lf 105558753935400) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 105014769614890) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 765703199876530214) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 9297942718657935556624) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 9150449851752004452406) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 122608700489796) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 118753162035248) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9664798854) (lf 3375485) (lf 945863679390908484) (lf 9664798854)) (node (lf 8781505959233624260750) (lf 981890277923356696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1008923970718318676) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 7305658325498614562824) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87970662170760) (lf 113262784528424) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 9150449837458353291292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 860280996711710732) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 882782497342357516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 1080981565829988392) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 6375997488) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 93462246850602) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 927820693713305616) (lf 352291) (lf 352291)) (node (lf 129757137633420) (lf 9150449853951027707962) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911055) (lf 108864469598278) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 9002956961756329164850) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 79169333690384) (lf 9002920943954426413126) (lf 13624270987)) (node (lf 12282388627) (lf 136347495596056) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1044909887320358920) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7748434236364146507923) (lf 1116999921649516590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 860280997248581652) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 7748434233061047418900) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 1008885487810838544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294601) (lf 8855274920576303972398) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 1062954527366152242) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522845) (lf 990889780730806320) (lf 3522845) (lf 3522845))) (node (node (lf 126456052375686) (lf 9298140877041540218896) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071978770998018190) (lf 927847081992372288) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 972888576562495562) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490135) (lf 1044942872669356088) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 882808886426894396) (lf 1204363)) (node (lf 15772115115) (lf 113254932480024) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 8855446067257749012544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 990910678095855704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 107214597963800) (lf 990907372917112912) (lf 5301723147)) (node (lf 31339772796951) (lf 85767544438812) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 860280996443275272) (lf 8120901657) (lf 8120901657)) (node (lf 16846315707) (lf 7748479262460251439112) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 963870381587218472) (lf 1564859) (lf 1564859)) (node (lf 123709890961569) (lf 105014500982822) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 8117459186528457113620) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1008885487810969616) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 945860937725395004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 107757508788272) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 9003074060844199149628) (lf 13355786375)) (node (lf 26941189349391) (lf 981884780365135896) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 666607514862911496) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 107212853379100) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 972882532000006152) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 972852292208951304) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 131948912214083) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 1080969471201902632) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 972870984376451114) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 972868784883105830) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 9150404794865009737744) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 981884780365381686) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 972885278027612228) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 1062964968028782640) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1179785) (lf 3506557) (lf 1062957271447371844) (lf 1179785)) (node (lf 35737416622097) (lf 1135012667535654936) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215052822) (lf 1080983764853276756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 8707610875103090622472) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 136347495235619) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 8855364982673246896156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 860290892316508172) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 972854491232010252) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569877) (lf 1135039060579942512) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 1117012562409111592) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 120959097602096) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 7231925411090868355114) (lf 3326229) (lf 3326229))) (node (node (lf 30239724199943) (lf 8855364976076177129488) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556295) (lf 8265069188806141919290) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 972886383981690950) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 103359462211640) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155085) (lf 107212047712272) (lf 1044943972181082182) (lf 1155085)) (node (lf 133602945163411) (lf 1080981565829988376) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603545) (lf 8855446081551400173658) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 6936777487219280986120) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 107214598209590) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021021) (lf 9150666010240467468316) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 846758100181942292) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 81369229623316) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 702640709391581200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047159879) (lf 8265006131814288850990) (lf 7047159879) (lf 7047159879)) (node (lf 16644964585) (lf 12818448440) (lf 16644964585) (lf 16644964585)) (node (lf 3490079) (lf 111055640920112) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 8855365002464456196160) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 118753631862864) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391835) (lf 990900775847247928) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 891816085681651772) (lf 872488965)) (node (lf 1400973) (lf 131948911853592) (lf 1400973) (lf 1400973)) (node (lf 1089990970954113218) (lf 9298239982621621616704) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 1044957723592818776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 13086916632) (lf 1062968266563715152) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1116978477548240924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034163414) (lf 846751500964691976) (lf 15034163414) (lf 15034163414)) (node (lf 9298289549712696230074) (lf 8707709954294892953608) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 1135014321366990912) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222010417) (lf 1135007169977434152) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564941984) (lf 1062954526560845862) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 972858889278717972) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 6715398548333900709904) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 8855274924974350483510) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 1044940129527726140) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 1044942872669356080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 8117459212916736180292) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1135007169977434136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610181) (lf 9298140911126400680014) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130775) (lf 666607517010395144) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 1116999920441557020) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279021593) (lf 8855274910680699322396) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 1004423672310235144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 8560235080896750436360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 1080977167783411752) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1098983323848310826) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 972868784883171366) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 9297996761853464100880) (lf 10805813393) (lf 10805813393)) (node (lf 15906611397) (lf 8855419040162426601526) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 1004423676336767044) (lf 7449927727) (lf 7449927727)) (node (lf 3260741) (lf 1098999263142838320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 9002956971651933814852) (lf 2885787659)) (node (lf 62126769446953) (lf 1008919572671741976) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 1117015860944044116) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 6936741458422261956616) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1080949679992766492) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 76972189941772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 9002776801278559600660) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 783705503086870544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 1117024657037197352) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 134153237332016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 846770193803214890) (lf 3473689) (lf 3473689))) (node (node (lf 88859811084653856798556166) (lf 1008885487811330064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1135009369000935482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1004423676470984774) (lf 62129722499121) (lf 62129722499121)) (node (lf 3227987) (lf 1044938474622779448) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1206980094371930116) (lf 878307490117713936) (lf 8117513257211776352326) (lf 1206980094371930116)) (node (lf 12685041813) (lf 1080983764853276696) (lf 12685041813) (lf 12685041813)) (node (lf 8120901719) (lf 9298239996915272777818) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 909801896486043656) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 1116999922186387510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559197) (lf 837765192095219752) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 81370236452884) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 846758099175309332) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 7600761199080276983824) (lf 221207) (lf 221207)) (node (lf 7047094341) (lf 927837186387722286) (lf 7047094341) (lf 7047094341)) (node (lf 7315742763) (lf 118760074313784) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 127550328602672) (lf 3227943) (lf 3227943))) (node (node (lf 31339370061833) (lf 837755296490422296) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096337) (lf 1008911876090396736) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 122610311200848) (lf 7852679219) (lf 7852679219)) (node (lf 3178845) (lf 118753162035256) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 1044953867785797688) (lf 286725)) (node (lf 10994736881380318601250) (lf 1008892084880637976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618231379) (lf 8265105220901695832128) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 134148203995216) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187981) (lf 1008913528579162128) (lf 9003002008747719229510) (lf 1187981)) (node (lf 1548437) (lf 1135030259721961496) (lf 1548437) (lf 1548437)) (node (lf 53332287332377) (lf 105014501302310) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255332443) (lf 1044909887320424456) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 1080959575597105192) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 990873288258060308) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 7453367392674450538516) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 783705503087001616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047159889) (lf 1008901980485746734) (lf 7047159889) (lf 7047159889)) (node (lf 15906726091) (lf 127550328922168) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 103359462211632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1062952873400860732) (lf 1105927)) (node (lf 1548429) (lf 95663149137944) (lf 1548429) (lf 1548429)) (node (lf 48933972369477) (lf 1080977167783460942) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 1062977062656868447) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 136352529055768) (lf 8117540285406610391122) (lf 11745222791)) (node (lf 1107989974220062870) (lf 7895990175650529263644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 891787499385962504) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 7969876220142187741192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107210772) (lf 1080977173353726030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788228421268288176160) (lf 1116994970222805032) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 860290894329774122) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 9002956945263654748180) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 8264925050528321617936) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 8043645207327418089526) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 909834889686761540) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 1044943972181000240) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 7748542345840383574084) (lf 1677860873)) (node (lf 1071961176664260774) (lf 927847081589604376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 9298239990318203011150) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 747672308692598792) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 105557411561507) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 860268902083624972) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8707908112678497615880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 136347495596072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 107758515421232) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 8117450189224807006246) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 8855301925681393827856) (lf 15101075617) (lf 15101075617)) (node (lf 120959836651660) (lf 7896071256936496496698) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 1062957271447494724) (lf 16175194287) (lf 16175194287)) (node (lf 3457353) (lf 882803388868755506) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10403029131) (lf 13086916643) (lf 9003056050843736145988) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 119852807913496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 891787497708060680) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 981891932828155950) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 8855401011470265925660) (lf 12953559227) (lf 12953559227)) (node (lf 16980353243) (lf 1062954524816015372) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 990873288056373268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386137229) (lf 79170474541072) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436399685) (lf 8855256906177794457646) (lf 5436399685) (lf 5436399685)) (node (lf 7584161833) (lf 972882534818578482) (lf 7584161833) (lf 7584161833)) (node (lf 3440925) (lf 9003001993354556440618) (lf 3440925) (lf 3440925))) (node (node (lf 100067236438150) (lf 8265123208911926280208) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071978770998051014) (lf 9298167921729048674362) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991730552880) (lf 1098987168514957382) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3359063) (lf 945863679390810168) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1098999263142838328) (lf 1138823)) (node (lf 11745452171) (lf 100059182333976) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 8855419045659984740416) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 107212852920344) (lf 1098989367538090058) (lf 1140973575)) (node (lf 134153036513428) (lf 819740897712603164) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120967257) (lf 115461539487826) (lf 8120967257) (lf 8120967257)) (node (lf 16980599003) (lf 7305757404690416893960) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 927848738507571264) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 864791188308672552) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 860280998456541222) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 8117450179329202356244) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 927820693310341136) (lf 1564833) (lf 1564833)) (node (lf 12101460473105837752328) (lf 8043744282121173909550) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15772246187) (lf 882808887433527356) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 1062952873400696880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 8560262131081817030716) (lf 9597689991)) (node (lf 129754989936780) (lf 864791188308672536) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045651) (lf 8265105228598277226574) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 630578718380752904) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854093) (lf 878304192388087836) (lf 9003002018643323879512) (lf 26939175854093)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 74773166686216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 7969885227341442498568) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 119859854393428) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 963875879145439272) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 93464864358442) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 91263223595046) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830173) (lf 6863008529720864587792) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 9298023804341949300790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 945863686705791044) (lf 1974509) (lf 1974509)) (node (lf 3440961) (lf 127550328799280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9664798854) (lf 3391869) (lf 972885277557784644) (lf 9664798854)) (node (lf 35737416622121) (lf 1008911876090232856) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426781003799) (lf 1080981565829988436) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077785) (lf 747672310303211528) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 87970662154376) (lf 117660831105064) (lf 87970662154376) (lf 87970662154376)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 105012756086796) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 972854491231944716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143888187405) (lf 1080987068958376032) (lf 18143888187405) (lf 18143888187405)) (node (lf 6912860231) (lf 1117010363385823272) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 115461539381296) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 846770192460939306) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 7896134284241535614992) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 108858027147334) (lf 16040911023) (lf 16040911023)) (node (lf 3293515) (lf 9003001997752602951730) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 107212047581200) (lf 945864778902536262) (lf 13624369291)) (node (lf 16308953267) (lf 138546787287064) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 1062924286098276360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 105013292957716) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 9002812830075578630164) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 1080943082922508304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5973352519) (lf 9297996778346138517550) (lf 5973352519) (lf 5973352519)) (node (lf 136355549880550) (lf 105015977410616) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 1098976173398310960) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652230) (lf 8855446040869469945872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092016033906830) (lf 7896134310629814681664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 1044946171204460618) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211609) (lf 1098986069003108408) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 8117450201319434911804) (lf 1597579)) (node (lf 102816082649227) (lf 5637472280) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 9150593972437638709312) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 990910671653404760) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 107214866432024) (lf 1098993765584617552) (lf 5301723143)) (node (lf 65424767508531) (lf 963856087935942684) (lf 65424767508531) (lf 65424767508531)) (node (lf 103972048137830297584173080) (lf 105012487651336) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16846250203) (lf 7969840191345168711688) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1008906378532012072) (lf 1564855) (lf 1564855)) (node (lf 141302345474209) (lf 860290894061338662) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969217) (lf 9002902902068126203924) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1080943082922639376) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 9150666020136072118318) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 945859282216828988) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 945863679390810160) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 891820483728162884) (lf 11208351879)) (node (lf 61026184060971) (lf 1008906378532012056) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 666607515399782408) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 981891931620196380) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953443865) (lf 9297978754052024352796) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 972852292678778888) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 1044909887320621064) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 131954482479188) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 1116998268757737512) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1044940128319766570) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 1044926379994775590) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 15906611403) (lf 1080963973643927606) (lf 15906611403) (lf 15906611403)) (node (lf 7584210991) (lf 1004421477313478724) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 1098993765584617520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3539325) (lf 1098986069003206724) (lf 1138699)) (node (lf 62126769446959) (lf 113255335444504) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 1117012562409111636) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 9002758780282980319240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570256915) (lf 136347495456808) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 9150512887853136592924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 882810539720867852) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 1098955282677432332) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 1080987063388209192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 127556167467056) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 7748434245155675324458) (lf 3375385) (lf 3375385))) (node (node (lf 56628540203047) (lf 9150512881256066826256) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 981886979388637242) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 972886377539240006) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490127) (lf 945859281344233528) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1206973497100812292) (lf 878297594512916496) (lf 1062958370958999622) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 1117010363385823256) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288983) (lf 9150593986731289870426) (lf 6510288983) (lf 6510288983)) (node (lf 1121531563521933528) (lf 846751500763332616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46730922074117) (lf 981891933365026870) (lf 46730922074117) (lf 46730922074117)) (node (lf 1581245) (lf 9298239962830412316700) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 945837291111645204) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 6420169578360718196752) (lf 270363) (lf 270363)) (node (lf 5973270537) (lf 8855301942174068244526) (lf 5973270537) (lf 5973270537)) (node (lf 7449976939) (lf 6375997496) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 5369167920) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 9150512907644345892928) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663525096) (lf 122610042732624) (lf 140753663525096) (lf 140753663525096)) (node (lf 3473755) (lf 1044943972181000248) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 9002920938456868274236) (lf 4630585349)) (node (lf 1941675) (lf 136347495235608) (lf 1941675) (lf 1941675)) (node (lf 981902380672499858) (lf 9298276011418640646208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306045013) (lf 1062968272133914712) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745239183) (lf 117660831105048) (lf 1098997064119550032) (lf 11745239183)) (node (lf 135801968418983) (lf 1134992876326158364) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 860290892048072712) (lf 136354476007638) (lf 136354476007638)) (node (lf 2072701) (lf 9002857859474782650376) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 113262784577614) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953509409) (lf 864793387331960872) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564909216) (lf 1098983323579875366) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 990873288056635412) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 6862972500923845558288) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 9150422830154240180278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 1062954528037240892) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506487) (lf 1062957271447273520) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 8560181070686570725444) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 864793387331960856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 8855446074954330406990) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7748299118475156291592) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 1135014318951071772) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 1044940126038065160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 8117540244724680163336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 1008923977362178134) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1117005965339246632) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 105015306240048) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 1044926379994841126) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 7600923328666862616592) (lf 12953329821) (lf 12953329821)) (node (lf 14832672909) (lf 9150666024534118629430) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 1099005860212703280) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 8117540277710028996676) (lf 5033271307)) (node (lf 62125695639569) (lf 1080977167783411736) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 1135030259721961556) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 801715503818473480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 1116978477548601372) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 945860934504169484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 81367618945044) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 819734300642705424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 1135039055815114792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 9002857878166480322602) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120682653817520134) (lf 1080943082922999824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 8043744288718243676218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 1044943978019749958) (lf 62129454063665) (lf 62129454063665)) (node (lf 3277139) (lf 1062952873400696888) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10537246859) (lf 927848735286345744) (lf 9002956972751445442630) (lf 10537246859)) (node (lf 16443220147) (lf 1117012562409111576) (lf 16443220147) (lf 16443220147)) (node (lf 5973401625) (lf 9298276025712291807322) (lf 5973401625) (lf 5973401625)) (node (lf 8389615731) (lf 74772159856648) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046450943836164) (lf 1135014320695902262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 864786790262095912) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 945837291984273428) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7969840197942238478356) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 702640712344371216) (lf 221199) (lf 221199)) (node (lf 5436383241) (lf 8265069182209072152622) (lf 5436383241) (lf 5436383241)) (node (lf 7449960523) (lf 118753631862840) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 129749620293680) (lf 3162411) (lf 3162411))) (node (node (lf 57728186064937) (lf 864776894657298456) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223377) (lf 1080969471202066496) (lf 6510223377) (lf 6510223377)) (node (lf 7986896947) (lf 127556167467088) (lf 7986896947) (lf 7986896947)) (node (lf 3195229) (lf 127550328799288) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 1062968266563715128) (lf 90119)) (node (lf 10994736874783047434250) (lf 1116978477548142616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026200147) (lf 8855401031261475225664) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 134155384815696) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286285) (lf 1080971122617221136) (lf 9003056051943247773766) (lf 1286285)) (node (lf 2007229) (lf 1117024657037197336) (lf 2007229) (lf 2007229)) (node (lf 8120901717) (lf 105015306608690) (lf 8120901717) (lf 8120901717)) (node (lf 8255135803) (lf 1062924286098341896) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1008913531397734458) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 1116988373152940072) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 1044916484390510612) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067569) (lf 882786896194338836) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 819734300642836496) (lf 1319067) (lf 1319067)) (node (lf 5973352457) (lf 1080959575597416494) (lf 5973352457) (lf 5973352457)) (node (lf 16040943819) (lf 129755190755384) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 945859281344233520) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 1098981670956695612) (lf 2617319431)) (node (lf 1941693) (lf 963865983540641816) (lf 1941693) (lf 1941693)) (node (lf 64327403610195) (lf 1117005965339295822) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980582645) (lf 1099005860212703295) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 138551552344088) (lf 8560262143176444936274) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 8043564128240474112028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1004411577682149384) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252196339615170568) (lf 1117005970372755534) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 96718788228421268019740704) (lf 1135009369000722472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 882810541734133802) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 9002983966861419020308) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830105) (lf 8855220860888101011472) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 1941739) (lf 909834883244310596) (lf 1941739) (lf 1941739)) (node (lf 3350935) (lf 1098989367538040880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 8117477227315245695044) (lf 2751602697)) (node (lf 1071961176664260750) (lf 105558753935384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 9298276019115222040654) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 6936723444023752441864) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724123619464) (lf 105557613084712) (lf 79724123619464) (lf 79724123619464)) (node (lf 67623924949035) (lf 8265006121918684200988) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817045) (lf 666609717040283660) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 76969572433932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 1080983770423492698) (lf 14698373275) (lf 14698373275)) (node (lf 1614018) (lf 138546787287080) (lf 1614018) (lf 1614018)) (node (lf 6912794663) (lf 111063492804656) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 972868784883367974) (lf 3375377) (lf 3375377))) (node (node (lf 1008911880453062800) (lf 9150449830861283524624) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129755929673868) (lf 8265006138411358617658) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 1098986074036666436) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 9002893911361545863218) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476770955) (lf 138551552344099) (lf 909835981749305414) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 123151745450008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061472918) (lf 8855419057754612645974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283625) (lf 74772159791112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 1008913530592428078) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 8265123215508996046876) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 1098983321835044876) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 1044916484390125588) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 963849490866044944) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973270597) (lf 7084387489496965791790) (lf 5973270597) (lf 5973270597)) (node (lf 8121032745) (lf 972875382422962226) (lf 8121032745) (lf 8121032745)) (node (lf 3473693) (lf 97860293378096) (lf 3473693) (lf 3473693))) (node (node (lf 126456052433063) (lf 8855419019271705673744) (lf 126456052433063) (lf 126456052433063)) (node (lf 999912930287337614) (lf 9298239979323086733370) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279994892218925104) (lf 111057050402890) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408215) (lf 972885277557686328) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1099008059235991608) (lf 1204359)) (node (lf 15772016811) (lf 102258474024984) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 9150566950839874437184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1044950569250971730) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 13086556184) (lf 8117513259410799607882) (lf 3154255887)) (node (lf 1499191) (lf 837755296490520604) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 118760074371160) (lf 6510288921) (lf 6510288921)) (node (lf 16980598971) (lf 7453331357280361742344) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 107215269298240) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 927841584031383592) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 105014500917286) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 9002893894868871446548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 79170474672144) (lf 1826977) (lf 1826977)) (node (lf 12101532535097922191368) (lf 8265123225404600696878) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9224444023324234301610) (lf 105015977574460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 1098981670956531760) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 9003002003250161090620) (lf 10134560903)) (node (lf 1433647) (lf 927841584031383576) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8855401038958056620110) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 6936606350433440595976) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361898509) (lf 878307490923020316) (lf 8707908156658962727000) (lf 44531361898509)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 122604673957896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 8560181037701221892104) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 123158389325908) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922720) (lf 981890277923356712) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 945860936517435434) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 846767993437683750) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 8043600150440423374864) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 7896134305132256542774) (lf 14832722117) (lf 14832722117)) (node (lf 2072813) (lf 945863680263340100) (lf 2072813) (lf 2072813)) (node (lf 3473729) (lf 134148203872304) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9664798854) (lf 3416479) (lf 990899676335702084) (lf 9664798854)) (node (lf 26941189333009) (lf 1080969471201902616) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426780905495) (lf 1117010363385823316) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 7969741112153366380552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 123158389325864) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 860285394758287372) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 1044912086343614476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302181895) (lf 1008926169741606952) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 118760074313776) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 990885382684278826) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 927843783457488954) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 122608834707526) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 882808885621522488) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624500363) (lf 878287698908119056) (lf 972886377069412422) (lf 13624500363)) (node (lf 12550824083) (lf 981902372551442456) (lf 12550824083) (lf 12550824083)) (node (lf 5973401685) (lf 9150593984532266614870) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 1098953083654111240) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46730922074131) (lf 878307492667850806) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107357) (lf 8855446047466539712540) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 105013293023252) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 846758097833099284) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 1116971880478343184) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047094343) (lf 864786791604420654) (lf 7047094343) (lf 7047094343)) (node (lf 16108036326) (lf 107764957872184) (lf 16108036326) (lf 16108036326)) (node (lf 3408159) (lf 103358120001584) (lf 3408159) (lf 3408159))) (node (node (lf 31339370061863) (lf 9150593946049359642640) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 8043708263219759530048) (lf 6510223439) (lf 6510223439)) (node (lf 132507124990184) (lf 115455096930384) (lf 132507124990184) (lf 132507124990184)) (node (lf 3277145) (lf 108857020432440) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 8560172059089269456956) (lf 1597587)) (node (lf 1053944579064422538) (lf 117653515862040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 9298167925027583557696) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867123) (lf 1044953873624399960) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 107215269134360) (lf 990910671452045392) (lf 5301985295)) (node (lf 65424767508519) (lf 1008892084880736284) (lf 65424767508519) (lf 65424767508519)) (node (lf 136904298930391) (lf 860285394489851912) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250171) (lf 8117414143935113560072) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 1080963973643681832) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942040) (lf 882810541465698342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 7748542319452104507412) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 1116971880478474256) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 9298239972726016966702) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 972882535489667132) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326259) (lf 972885277557686320) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 7748524331441874059332) (lf 13355835527)) (node (lf 25841409253391) (lf 1080963973643681816) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672078421) (lf 8855419053356566134862) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130803) (lf 6936642379230459625480) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398537) (lf 1008913529384468508) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023593) (lf 837755298235498524) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 1004421473286946824) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 1062924286098538504) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 136352529055828) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1135012667535654952) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1044928579018416170) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 846767993437749286) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 837748701165731856) (lf 6509830161) (lf 6509830161)) (node (lf 14832722061) (lf 8043744286519220420662) (lf 14832722061) (lf 14832722061)) (node (lf 7449960527) (lf 990899676335603775) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 1044953867785797680) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006739467) (lf 3359103) (lf 7969939303522319876164) (lf 1006739467)) (node (lf 62125695688721) (lf 963883575726948376) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 1135026961187029076) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 765686706665242632) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 136352529055784) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 981870486714220572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 882782499154460684) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 846753701128798220) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 702640708586242064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 1117015860944044072) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 129755190755376) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 9002812842170206535722) (lf 3408153) (lf 3408153))) (node (node (lf 56628003266567) (lf 9298086833846011674640) (lf 56628003266567) (lf 56628003266567)) (node (lf 61028197556239) (lf 1008908577555513402) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 1004421477447696454) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539279) (lf 972880879511109688) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1206980094371930122) (lf 878301992559493136) (lf 1098987168514834502) (lf 1206980094371930122)) (node (lf 1089973376620322962) (lf 1135024762163740696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769431) (lf 9298167939321234718810) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315186392) (lf 882780298319167496) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 46731190509573) (lf 1008913531129298998) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559197) (lf 9298275991627431346204) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 1098959680723943444) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 6862891436130552741904) (lf 270359) (lf 270359)) (node (lf 7047012361) (lf 9150449847353957941294) (lf 7047012361) (lf 7047012361)) (node (lf 8255283307) (lf 115461539381304) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 115454224302128) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999399) (lf 85764591550488) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 9298086860234290741312) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 120959097602128) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 111056043720760) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1409392645) (lf 3309933) (lf 972880879511273532) (lf 1409392645)) (node (lf 12684976269) (lf 138546786926616) (lf 12684976269) (lf 12684976269)) (node (lf 1089988771729391762) (lf 963883575726997582) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724918087124272316500) (lf 1098997069152944216) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892722831) (lf 119859854393368) (lf 1044956066809086032) (lf 13892722831)) (node (lf 855784546461073558) (lf 6862972507520915324956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16644776150) (lf 882810539452432392) (lf 16644776150) (lf 16644776150)) (node (lf 68727732084845) (lf 7305793433487435923464) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48932092846101) (lf 963883583041880142) (lf 48932092846101) (lf 48932092846101)) (node (lf 70922862534705) (lf 102260219002920) (lf 70922862534705) (lf 70922862534705)) (node (lf 876645) (lf 105014769352746) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 1044916484390387732) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 7084333429808762830864) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 9297996782744185028662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 1098983325056270396) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522871) (lf 1098986069003108400) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 8707755023276515573828) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 102260219002904) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 9150593980134220103758) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 8117233999950018412552) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 107214061027368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487979) (lf 7600923335263932383260) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 1044909887320743944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 8560262102494514708488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 117653516222504) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 12818251824) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 1062940778772758566) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 864770298930003984) (lf 15100813469) (lf 15100813469)) (node (lf 15906414733) (lf 9298276005921082507318) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 1044942872669577284) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 1099008059235991600) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885804043) (lf 3506559) (lf 8560262135479863541828) (lf 2885804043)) (node (lf 62126769446929) (lf 1117005965339246616) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116164807) (lf 1117024657037197396) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 74770549178376) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 1134992876326518812) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305051) (lf 972882532268441612) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 882786895388868628) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 837748699420622864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 1135043453861691432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 882803389875388466) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 9002893906963499352106) (lf 3522841) (lf 3522841))) (node (node (lf 100617059360903) (lf 1134986279256752144) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 8265105217603160948794) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 1044943972181205062) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293523) (lf 1098981670956531768) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155211) (lf 107212048072720) (lf 8117540278809540624454) (lf 1155211)) (node (lf 1466517) (lf 1135026961187029016) (lf 1466517) (lf 1466517)) (node (lf 66526426882073) (lf 9150666047623862812768) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615723) (lf 945830694041878536) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472861) (lf 95663149137960) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 8117414150532183326740) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 8043483056850111528976) (lf 778267) (lf 778267)) (node (lf 7047159877) (lf 8855364992568851546158) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 122610042732600) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 134148203675696) (lf 3195179) (lf 3195179))) (node (node (lf 57727649128457) (lf 927827290380009496) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 1116998268757901376) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 127550328922192) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 134148203872312) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 1098997064119550008) (lf 155659)) (node (lf 10994736881380117200906) (lf 1134992876326060056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 9298122889031309770816) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 972892981051457618) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 990902974870585418) (lf 1171471)) (node (lf 16443220117) (lf 1135043453861691416) (lf 16443220117) (lf 16443220117)) (node (lf 5973385241) (lf 12818571320) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 1098953083654176776) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1080971125435793466) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 1135002771930857512) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 1062954525352886292) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067553) (lf 7748515297854340235284) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 837748699420753936) (lf 1319063) (lf 1319063)) (node (lf 7047094281) (lf 1116988373153251374) (lf 7047094281) (lf 7047094281)) (node (lf 16040943787) (lf 134153237332024) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 990895278289027120) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 9002956967253887303740) (lf 2617368583)) (node (lf 1941645) (lf 1080959575597105176) (lf 1941645) (lf 1941645)) (node (lf 48933972369429) (lf 1135020364117213262) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105330) (lf 1099008064269221996) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892968591) (lf 107212853018652) (lf 9002984000946279481426) (lf 13892968591)) (node (lf 35737953558569) (lf 8855220867485170778140) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072694859) (lf 909832137216704520) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 8560172030501967134728) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 1135020368882270286) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115624304800) (lf 927847081589604392) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892547) (lf 882798991828877354) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 9003001981259928535060) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 9150368766067990708240) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 8855301946572114755638) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 107758515519556) (lf 16980517101) (lf 16980517101)) (node (lf 3375425) (lf 115454224498736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751668233) (lf 3219847) (lf 9002920942854914785348) (lf 2751668233)) (node (lf 1071961176664227982) (lf 963875879145439256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 981902372551442516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170764) (lf 107215269134376) (lf 87970662170764) (lf 87970662170764)) (node (lf 94902964506261946789871642) (lf 8855301932278463594524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 846753699786522636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1008923970718318632) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 12818448432) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1044926379995037734) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 8855301948771138011194) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 1098986069003329604) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 972875381953134642) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624254603) (lf 79167186206736) (lf 7748542346939895201862) (lf 13624254603)) (node (lf 12550856883) (lf 131948912214040) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 972852292208689160) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 1080971124630487086) (lf 14161436819) (lf 14161436819)) (node (lf 1548475) (lf 8855419025868775440412) (lf 1548475) (lf 1548475)) (node (lf 16980386013) (lf 860278798225293332) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 1098959680723877908) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730837) (lf 981863889643962384) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012421) (lf 837765193840148526) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803303) (lf 1044932977064927282) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 846774590507466800) (lf 3490077) (lf 3490077))) (node (node (lf 126455515504774) (lf 9150566924451595370512) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071978770998050958) (lf 9298276008120105762874) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 972888583004946506) (lf 132507192107241) (lf 132507192107241)) (node (lf 3424599) (lf 990899676335603768) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 7305793462074738245692) (lf 1597575)) (node (lf 12550758539) (lf 105557411561496) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 9298140903429819285568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1062964968028889170) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 107214061027352) (lf 9003002010946742485066) (lf 5301739535)) (node (lf 31339772796967) (lf 864776894657396764) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769369) (lf 120959097626716) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 846751502105542664) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 100061195714600) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 860285396503117862) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034753) (lf 7748524305053594992660) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 963849490866176016) (lf 1269911) (lf 1269911)) (node (lf 12101532535098593296392) (lf 9298140893534214635566) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1941613) (lf 103360469008444) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 891820483057057840) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 8707908141265799938108) (lf 11208302727)) (node (lf 26941189349415) (lf 100061195714584) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 9150548944137946316878) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 7969624018563054534664) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 927848736091652124) (lf 9003056061838852423768) (lf 26939175837705)) (node (lf 66524279136297) (lf 8043600157037493141532) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 945830694914506760) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 945830694042075144) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 131948912214051) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1008911876090232872) (lf 1597507) (lf 1597507)) (node (lf 133056612319426) (lf 972882534281707562) (lf 133056612319426) (lf 133056612319426)) (node (lf 3187075) (lf 882796790993518630) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 8855256889685120040976) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 8265069186607118663734) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 1004418178778546244) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 990907372917112880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122438) (lf 3441021) (lf 1044942872669454404) (lf 1122438)) (node (lf 62125695688745) (lf 1116998268757737496) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 1008926169741606996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 8560036922513145774088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 131954482479144) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 8265069172313467502620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 105012756152332) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 846753699786588172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 1080983764853276712) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 118753631862832) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 1098971775351783466) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 8265069165716397735952) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 7896134307331279798330) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 891816085010481208) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7453250302387237781643) (lf 79169333821456) (lf 990900775847329862) (lf 7453250302387237781643)) (node (lf 16308986035) (lf 1008923970718318616) (lf 16308986035) (lf 16308986035)) (node (lf 66526426882133) (lf 9298167937122211463254) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284712) (lf 801715504221143048) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944596496389) (lf 927848737836482614) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980091067) (lf 9298167905236374257692) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 860290892853379092) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 882786895388934164) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 1134986279256260624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436399625) (lf 7896071250339426730030) (lf 5436399625) (lf 5436399625)) (node (lf 16644907238) (lf 107758515421240) (lf 16644907238) (lf 16644907238)) (node (lf 3440927) (lf 107756703383600) (lf 3440927) (lf 3440927))) (node (node (lf 26940786663433) (lf 9298167898639304491024) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 8265069192104676802624) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541484) (lf 122609640030288) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359067) (lf 972886377069330488) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106662426919046) (lf 3342691) (lf 9002893916859104002108) (lf 106662426919046)) (node (lf 1548459) (lf 123151745089560) (lf 1548459) (lf 1548459)) (node (lf 133605092909203) (lf 9150666030031676768320) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 1044953867785855064) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 113262784528408) (lf 1044953867785797712) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 1080949679992406044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007638) (lf 105012487716872) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 8560136001704948105224) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 1116999922857476160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 1116992771199516712) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 91265841102886) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050873) (lf 945837291111841812) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 1134986279256391696) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 7084387493895012302902) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 990895278490615868) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359031) (lf 990899676335603760) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 7969885260326791331908) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 1116992771199516696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51133264076821) (lf 9150566958536455831630) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 82208726765350394861289480) (lf 1080971123422527516) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 66524816023577) (lf 8264979100320919928860) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 990866691188293640) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 8117513223126915891208) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 138551552344148) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 1008919572671741992) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1062954526829281322) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 882796790993584166) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 8855274904083629555728) (lf 6510092321) (lf 6510092321)) (node (lf 15906463885) (lf 8265123229802647207990) (lf 15906463885) (lf 15906463885)) (node (lf 7449927759) (lf 990899676537126980) (lf 7449927759) (lf 7449927759)) (node (lf 3227973) (lf 1062970465587003440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3383707) (lf 8117513256112264724548) (lf 1812045835)) (node (lf 35737416572945) (lf 981897974504865816) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748119) (lf 1080987063388209236) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 765686707202113544) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 138551552344104) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1008892084881096732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 105012756348940) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 972854491232206860) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 79167521751056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 1135030259721961512) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 129749620613168) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 7231970447087142141994) (lf 3424537) (lf 3424537))) (node (node (lf 56628540137479) (lf 981863889644453904) (lf 56628540137479) (lf 56628540137479)) (node (lf 100948774286038799349235726) (lf 1080966172667183162) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084186193) (lf 990900776048754758) (lf 70926084186193) (lf 70926084186193)) (node (lf 3162451) (lf 990895278289027128) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1206980094170578948) (lf 878304191582781456) (lf 7969939304621831503942) (lf 1206980094170578948)) (node (lf 1548467) (lf 1008926169741606936) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 9150666044325327929434) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410180968664) (lf 891787497708126216) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10182728842672787832836) (lf 1080971125167358006) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980123837) (lf 819750793317302312) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7231970434992514236436) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 7084252365015470014480) (lf 778273) (lf 778273)) (node (lf 5973352517) (lf 9298023799943902789678) (lf 5973352517) (lf 5973352517)) (node (lf 7315742795) (lf 115455096930360) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 118753161838640) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 819740897712504856) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 981890277923520576) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 120952655151184) (lf 7852679251) (lf 7852679251)) (node (lf 3539291) (lf 990902974870536248) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 4630618117) (lf 3342701) (lf 990895278289190972) (lf 4630618117)) (node (lf 15906349227) (lf 819750793317302296) (lf 15906349227) (lf 15906349227)) (node (lf 1089990970752647314) (lf 981897974504915022) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781798484) (lf 1044956066809110620) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 123158389325848) (lf 1098999263142838352) (lf 11745222795)) (node (lf 1107989974220161190) (lf 7084333436405832597532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354476007638) (lf 882780300131205128) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732019293) (lf 882780299124572168) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48932092846089) (lf 981897981551394894) (lf 48932092846089) (lf 48932092846089)) (node (lf 96716463925156082222497824) (lf 1008908577555300392) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 1098959680724140052) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 783705505637187600) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 7600923349557583544374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 891820491177246788) (lf 16175177963) (lf 16175177963)) (node (lf 3359035) (lf 108857020432432) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3449251) (lf 9002902928456405270596) (lf 1122313)) (node (lf 131403384971407) (lf 981886979388424216) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 9298167932724164952142) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849055752) (lf 107214597963816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624059232307) (lf 864776895999770652) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029609626) (lf 1044957718224109576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 8560280116893024223240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 1117010368419266646) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 123151745450024) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 105015977410608) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 846767994779959334) (lf 3260685) (lf 3260685))) (node (node (lf 12953329809) (lf 8043645186436697161744) (lf 12953329809) (lf 12953329809)) (node (lf 15906611341) (lf 7600923351756606799930) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 1044957722250641476) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 7231970451485188653106) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033517067) (lf 3539327) (lf 9002983993249698086980) (lf 5033517067)) (node (lf 1466419) (lf 1135020364117164056) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1135039055815114836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 846751500763267080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 95663149137955) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 8043744272225569259548) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 972854491702034444) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 945837291111579668) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 864770297587499024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 6863008546213539004462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 105015306485810) (lf 8121098345) (lf 8121098345)) (node (lf 3375389) (lf 972870983906623530) (lf 3375389) (lf 3375389))) (node (node (lf 127005875364007) (lf 8043744265628499492880) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 8265123232001670463546) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225344864161882050265136) (lf 1044957722384859206) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3342675) (lf 891820483057057848) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10537279629) (lf 963877532305375248) (lf 8560262136579375169606) (lf 10537279629)) (node (lf 2007219) (lf 1080987063388209176) (lf 2007219) (lf 2007219)) (node (lf 6510288981) (lf 9298240000213807661152) (lf 6510288981) (lf 6510288981)) (node (lf 8389615707) (lf 972852292208754696) (lf 8389615707) (lf 8389615707))) (node (node (lf 10470203538) (lf 927848738104918074) (lf 10470203538) (lf 10470203538)) (node (lf 1548445) (lf 963865983540641832) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 972882532805312532) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 9002857866071852417044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 8264843985735028801552) (lf 188431) (lf 188431)) (node (lf 5973254153) (lf 963865983540953134) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 120952453587000) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 882808885621522480) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999369) (lf 85767544340504) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 1135012667535818816) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 129755190755408) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 972892974139195448) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p28325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fc232446389fe118a14ec31305390a8618982a086bb0cec1ae435986760d621adc33b06b5107e19f841e88bf13fc22f446189fe1182194c30f06510c9e1878326898313f426044bd89fa12f225dc4fd097512fe27e84be8a2f13ec28b451589f6145228cc4fb0a310d8619d8360a2eb0cfc8ba42fd83760bf2878c4ff21e143e618990f8a367048c8d8c8070eaf20fc3ab40498482028c04d80488edb1db40c1474f90021d3c07c47e9901a1fa23ccc83f0f3146be7bd86a71ef946968d2861ca35b170c2f551ab84120b3a8d4c0411cb9469e0208e5ea34b1eec41951a39d8220ca8d0c033233a079a8cfc5550a9a19ba1b0c03b0aae0d828cec0a3013e005a82ac527001e079a790c4f30e2a1422784c7150906134c07890a9224e4662783cf09084a10f421c8f069e133c84219842f1e113c86790844520a9107619f841ca3370c5404d90e2a33306a416d9197825a055a8cac70d09ee463420187ef0fe2215c42688030fca1d1c0ba844ea3271c3424084d3215246460d5918f901e055c3b4c7b30ed145fe0db917ea31b04cc34284030955462e34682d08a1b13cc28651898a9a15ba237c489090211bc53751878b7e16f42975185900e20f641f883ca15313cc0d584d30a11282e8549185141e0aac5055185856e0ac458550a985720abc15a8a2a9e4f3c9c44682b7118d3c9e15c82b5112915ae2a6856a884f3c3482f842720b12c5e7939061086242a220ec60f083928de58b8a36a3071c642d486c8a04f3bfc8138431202d46067ce8ee708623eca20ec0e70839235646a89170566228a8bfc4f30e2a142488a83229753149c00781e885a70c4416947858af201642908205102e1e943c24b1797520acc1548b1697532ccc1568ba8946f28dc50d82a7149d45f606e841ea2f7003c024517981fe00340245177805e07a28bac4fd09fe10628b9c5550aa21bfa8b8c20905a1098e0e58262a2df0cfc06e841ca2db1a3416951118e3244428b5c33f083945a646488970566242a8b3c2a30222013a8b2c33b0a960d728b1d03f208e0f3482951618a9a07928afc08d04750b5618882d4a2bb0c4434682d4a2b704e40b65159837201fc0634247862a091a8abc30f03760c9a8aac0af22a7260c4c4825313254546121914f8b96171c297514d83920164103514ba29641741ba9036a2970e041b4907e865b1ca419651499db6397408d8f76a28f1bbc3728674a28b1c1435850d5866a15f486a913ea287007c85f51418622180430282d0a27f072402f8206a17f14dc1a147bb90021eea760c8010e9d204e15c861c8ea31e943a847879d6e3b042178ea48eff148c29286988ef3155c85f4747890214221f3c4fb013a0f9a0edc7290a31041e38e86cc80330ffc0da871109e616cc186808d0576200c404885710521dac3c388550e8e209c89d823b017602f42f085e3040214fc0128059003215e429882070f061dfc40088370e6a204c3bc80090a42076c083862f03061b8c095867905a944f639481c3065544ee2d9830d04aa023411c51398136031a17ec2fd226f1c7419551358e120c82899c4f30e220ffc2855131837e0caa86bc53521ad44be89187170dfd146e394851a8f17017c10240cb908a1e2a062c0cb031203124cec24f04b2267228dc4fb0386146a061c09d01850a5e1858296a2270c1c889512d867600d4053836084e3005c8608271054144ae20a8c1ea253215c3c35127900a1d864268760a24b123c87051238d121a1c2975121861e1c8c196511f861e0cb288ec12f0959446e2d9824f0bc5436e28080a721b5446604d80c4a22f13cc0db91130a1644563d7880b901a202a889c1b7064944462de86fea21f13f418886970dfd05c60e1832c82df05bc0c28170a21314848848598a21b111406780fa8cef170c2f746738cee1b9c339510b8d4a1662884c819108a2042883c5d50b2944162bb8594a20715e42ca51018d4e147287fc3671fc943f63db881b906e206a87dc6a70c3d1cce39988310c3d43e6322811505411f163e288450f6943de73f80af1eed43d629c8021088a0d0a879c43301a203ea878c645022a118a877c1ab030614243b5885710051d36410874c8cbf197c33286fea1db041431590eb824e43a632d90e78eb6203442050e58b8217ba871c5c3048d438618581030c5a0a6432d879710ae20e22f9c68b0979166e27d851a8b2f198c33586fe8a3b166c28e85968bdb17b437485f2a1bf15dc2cc46958d2a0b4286ec0d901ae068286dc5cd07cd091618a82448da314042e683ea8d9f1b3c37286d0a19f14041f3477ba19e1dea411c6e30bc6215442b88228f7f21143e2472f8e5e1efa86cc8450ef5000e00180010af2081286bc6a70b311f6e39987da8f231ccc3c8478d8f8e20dc3ec47778eee211c3c650d587361cdc3c150d38b3243463e290cf908a20623e5c8470eed090618a82408e6f1cdc3e550cd8e16195a3bac8450ee90d1619c8344a1971e3c864c8370efd431e40490c590521d1a861c10f0226005a860c111021a005a195c30f065542fe01d81e8a17b13f41d083e6a1771e7c42b884886470c1c19150b9890612042358a72a16f0d9c1c0837d1d5542d637686e502720b4a859d0b3122a21e412a88daa16742cc4738251110940be81785d90ba63e22817cf8b0bb640ba859c25304ba21ca858c1b70641) (q (ReplayFast.packedGroup 6 0x4a2e0788154a5131fc4402528786460564942c7670f5d44d62d8808f226913ae38d84eaa5071c948765281a4ae082419581850312494290ec6f1243944c63939130a49f04b49274137826a04dc00b524f85be493a93fc103024d49f60df9136a387158c02291c2a4f746c409452798dce1bbc36652778e86207a93ac7cd07b149ce31e86fea4e316ec1ec46098c121bfa937c1bb24db1c9c19542398b7608e2935c6e9048d49a63d7926790161432929c13924a51cde39b8770a4cb007c03b52638d16137c3665261811a16cc89a525f841248740c8915ca4bb0b843848322a4b7069c92c85b985be16e292cc4d50e0e142a92bc2090dca1ba416a81912439495627386cc8033095400c52538412494690e86f105a9493e34082caa49b1c9428c524b8e4a46aa924c7092489491e39385f0a48b0c8c359924390621ea2920c7a5095548fe3e18808a47b1f9c228523b808602f291cc13b23fd48de8ea85e0a46b14348d88126a3771c448dd9132a4671c6c27391d8817f010c24680bf2463431c286522f8642474c093522da1820a8a915c09507b548a634b84c0a44f03c409152258b5617b22dcc681025a0c2426a8707035613cc40188050f3e1d8441882cb0592055c0ac86b30d62435402c85790bf2033c2ca881921b2032c290820504c618c42dc8810a4470ffc12e91e2a443094404682d786461d2405d42738d2204f413982d6a43716cc129921aa43f026c90ec2090489486e8f9882d0bc148661d583c4a42f1da44295215838202740645213826612b2908c09b22b1483e8dd850aa41b15340f344eb837a13ac28c520b89ce14628d5c1bd2355475e8eb8120a41304ec25f52078b620f62902c0450179480e09784cf240319fc25651ff874212fa8f4c1ab23d147f604081b923dd47ee1d090daa3f3051434b84bea3ef03c40ab51f58106031a2f2c1210eba1fda2efc5e50dae177a8f9c1a923e31c4c19151ef813a031a3a4c7490f5d47b604d8244a3d71c5419151e9a266449c0ac51e78b4e43928f2c09b2391478e38a832323c3445428551df904e178a8eec0830791476e2d8834907b520b63d8882ca3b3070428c51d78ec21d528eac82b0a19474e3ad87aea3a304bc33f91cf880612aa8e6c50b1057202c4155125a24a02f28e5c09b041247262e18244a38f173412251c58a9615ba8e1c0bd224a178a8e0d0c50ec946fe3ed87b8a37b19fc25551bb8d6646e64188804a36f44cc8dad0c701790cb6187832ca35713a428c51958f761dc28c6c811100545c639c8802a2cf06ec88f515f805600b40d047358e6a1dc28a8c183102d44d605d85e1224b1d2c416511d8b820fa288bc67f1001444604780bca21b1c1c885c4d50a1143be2178edca1db16ac33b50e18b86090a3d1c7a3101d435635885350d65006618880188f0b07243c24271862609c285fc4f321dd42c631591949e4f0c4c8b34a37862a45424cec47d21d9109e78384268e8f1c343a348d58562438242fc53522152176183911690b70ac48924859862246aa42bc4f523191a263449110909b017c86a484b9e4e2352423c30d22bd211618a9170907f282c51b483784b626720edc4fb03b520a61839134901b0cc485f478b8afa1e2a400c4f5223905c639281708feb0084886426183960982192c307064908e618682388407072410142078392081a102c1c904090e7e19a839e8a1713cc285429986160a620ecc1c703b108ee186823a846f0c3411b439b866a0e6a132c1cb04c91ece18390b086430c1c190431f860e0c7a1a1c3310685103619b840c86a70ccc1a94409866e1022208c3370821102e19b840a895b13d425643d989f20f62254c4f509511dbe3d9876e8f631ecc3d847a38f661e8a3cec7b30f391d763d9875c8e971ecc3a54183901a060a3b3c80d0ecd1f4e40687d28f4b20343fa4749901a1d223adc80d0eb500263d280088e871e943a147958f4a1e5239ac8010e691d0640087408fbb20043ee48279052209a3e8c8290fa11f0e41487c28f1320a43c447e7907e1f9a3e0c83f0f8120c6426884a8fe321343f8481190ae204239cc8570e711fbe42b87ee8fc7215c3f147cd90ae1f323cfc8570f3d1e5e42b87969043208441847ff90421ffa3f6c8210fd91ff641b87fc8f8f20dc3e3473d906e1cf23f5c8470fd5148642285208e5b211439647d7908a1f5a371c85f0dc5215642c86e2902f2174371481590b61b8a408c8550dc5148640885208ee7205c2904771902a14820c1c77103051dbe3b981828ed71dbc0c147398ed6060a004c73900111cd639a80088e631cc4004472d8e5a0022163c309058d0b2618482c885970c2416544ab89ea12aa227c4f7089d114627b845087af13e41eb43db89f20f6a1ccc33507310e7619a839c872f0cd41cb440f866e103a284c4f30a11141627985048a0f13cc2834f21836e3c828c5c311231517ce27e85f2865b070c196516d862245b28bec33f22f944ce0da9132a2271c54889513f8afa44fa89cc1bf227143d619890f4a1c70c54871469586221a52121c3150485092618a824887d714041f544b989fa12e21d5c33d07550f9628083e487c714041f143e98a020fa214fc313053d0a8e18982a2854b0c4c1524419867e106216bc31105ad0b4618882d0859f0c44167441b867e106a1afc33b06bd119e27f846688cb) (ReplayFast.packedGroup 6 0x14dc13f8ce5044e389a653c27f1b8932861a190fd0b2932760ce818b018d1eee3dd90f4992b10cc2fb90fa992310bc30e41eb9a820ef46aa40f79b920c4418a80f70626079429181e30016085499093310dfa1bb40f58d331922325404182271a3a17ac69480b522a53256188831501ee0c4c0f2852303c6002c10a93311a664c846c68c91033a062c2d58d1d0182335a0f5c0f726424cc40f58c951bb632ec1b78dfa992b357c07b831506260c440f2852303c6002c10a8d0b26424cc40f5819d031603046c685ab044a34346508c9d192a326c1d78ca69a1b0c440c5819319ae350469d8d3f19960ee415e816d1aa234340a9897499af0c5418781fd22a6455405a8cd69b1b06740c580c10dfa1bb418986f9061e17ac11582850cde20fc69e8ccf192e02bc8a94d5f81ee342c990933103d61bf43768083044e088c2f58d5f1942327464a8c9b0762329e15e8ca9194e0f344264d5f9b1a34ec8a980b51abd36361888d8d1a8237046c481fd0baa0af45904d8d8dea0c4437683bb0d9a4cd499c80b51bfe36346fa85d5266d4ce637686f50d9a0c446a38d551a7e35442e99337857a1aac5f253358622454c6a38d551a7e174c99a5153862a0c3c0fe9152a66b0af44db4dc981ee4c846e480f6a667095412e8a20a66303dc189831522c137260f5933101ee07ac1b4837b1b914cc6650836319514cbe3348568a65b016402d8d251a2a368a995d0e70245499e3618626a347208430e4d1b895e1062685c31106260c540f181e5001a342a68cc0650429345618883151a27162c03682149a231fa440b4d0f8afa0e6a3cdd2670f35343605780b11a8d342e292827499cf13e404a818283d70c4c18a8557007607aa663c03106bd320e02f857d0739204e3cd875b02451e4e301862684670c44189823181ce183c13a40f79a2203dc1118d130432342c686822706221bf43768315061e0c64118827f1a1e0af45b28b1b049e17bc5e342319a26343418c8d190dea1bf43768315061e346c36486a716ee2cd412785ef183103de663932b19ce00746868d11265a344c1808277050a089410b82ff1a1e346c68c8d0b0a6a03dc68a85f9019e0524131879301963b0441780f9056e18720a4c2ab0552468a07bc535019e331c00e8c8306220c141898315061e03dc0a4814b1a2a204c58d8b0b15f62cd41628291052608cc11886a322a1204e2fc80cf265e098c3c980cb1d8220bc40980f8a65f0ab415791a381f2468c30e40f7803a0c4c1879327151e2ab439f82ad0e9a03da996cd111a1a339c663819d0316064c18a830f05b2053418c8169151e2a7c12680c712ed4cae68682831a2609f46878d1105120c44189830f06324cac996821b1a160af45cb82ad14754cb66898d111a361bd43768313061e346436486a717560ab4528532b8506344c13e8d0f0512346c37a83110dda0c3c58d82bd1a16086c68c93298d921a9c59a51078a62441a68ac445068a3452993c05900ed453615e8579229945be229916ea64b114c2a5835ea64717e430e517d8c0645f2990c313062a00bc0f1531f86121a0440852c183120644960460d8e2606cc12e82d68c131834304531d8d021aca953c017233a4a9a98dc72523b14c660e093178e4a166a98ac189219d4c4e28491850cb94c460c784c0a4e30254938530f8dce1bdc2f552c5836a023c962850ca61b02040dc816ca617051434b84bca5771c1c95d53098e4219c204cc0970132005a905c71b24151d263a48324a60f04b434082c8a60b139c98241db8386076a982c71b0b5a0bbc36653038e0e131c28553018e2a4bfe0da83fb0a190a66319810b05314bf60df9120a5f713540ac52f99f460da47cc52f789aa2d1297ad2ef0f3b1e7440752f3a182005c13482a0a273020c89c52f1837e0bcc1934ad187f20fb456852dd85624b72977c2b1020618b414c52ed88f229ba975c47b092231b2974c48d091611fc53450ffa00643fc7f752e7822a119a91ac1b124694b9633f920ea5c706c409352e18c56195a96ec10325b9039607280e103414b7e005804ea5bb1c340d8848f24694b6e0df92d98e4e447a93ec2f724f94b5e374911ea5ab0bdc194527f89c214628bfc72721c93106021927e93db1344241917e93a7274c63e89f107ea31024e9c9d307fe0fdc61e49d393da0fcc4e952d38b9a029c1f452b382164aca8f5c1b723d54b463429212a59f023c0d383f524b24b3686380baa26b1c440da9134a597028c0ee8246a2e313cc23b810522e2143295ac5cd25694b260218126a58f049c3ad879aa55b4ab40ab52c587b24b0e3e88808a2b70214176915aa58302140b452bd89a206c495e52bf822a119295ec483257714248dc86b0a41f1c1c90752b9a33a091a95bc33f067a12ea95ac0a7048d4ace3198296a47b0e8495947cfa47a1f3a959c6e50dd24ac625f92af8322433a956c7670f411dae3ab876aa557485c35852a984b601048da52a784160912952c3090f3e1ce416481012547097c1504737832212fa29ec3db07b214f439b839ca543155c01d835ea5030b94940529f8412471e05391c6a53b01cc3a187bca5371bd43665299837a493294bc0810185457e8af8016a52b46e4284529383220322948c7570f560c928ffc68b23fd4a3e2d485eea4f706ac24180f124f642a2946c13b09c205b28f1c1b723c5))) (q (q (ReplayFast.packedGroup 6 0x367285bcebd216e3a8a9d1c03908b60d7a975d2eb18b14e4e37886e927254e8684b85d521314e7e381939d8c5a040c8a842a5805e00b4152539b8e1a06c4247850ca71b06dc9c6523fa47e14322eec70b0bb94e660e0859aa72306bc9c85397a36614329cac34908a14e4e27386c6a723123c9c640c1832e03029c7cf21222a1eca9c6c71524d21eca9c5c1bf223d461624591850a1901e6316865a80eb01e40008074a32b465487a516580624592412c13905a5177631685dd0cb620f441253899012209c2ee538796622d6415b8a18a70b06e4064537180620d7299bc0cf26810cde19b9336a2e306c48b8526184aa498205fc1ad017d0b5e0d982d684e314b4138536b891a4dc270cc5371c3136763818d9c906714d441952e5898e4b92962c3f5258944d61fb9134a5f706ac97d52bd8e0e4af2620c1ad1881486e389921aa44306cc91050b188ea42c29afc54726d542e60d5935e88df11bc85c52cd836a4b329a5c4c926954e0e00f8342a1bf14dc86f4ce7861a339a929c2ed24a5476e1f791daa44706d491151d1899a47423a3c4f30e8d216e386885aa7030b7c98353058d1a4c1293fc1bd24fd49760d4925ca51b06f49465259835649628ffc4e323fd48e62729238a2870cc48a1478b83921e2a0b8c30f02e11ece38a87b2a23b027488e537f830a0644063537d80b215e410252bf8c8a4afa9bdc5470a921bfa8ddc4d5237536762408d9c852f18b414b5379841237d2032c06500c209129bbc50b25860f6a9bac13b09794dce0de8516a6e3011c15692e2a6df1bdc3788611230d4db6293856893a327441bd836f206d274675583631d45273e4e889cf07e20ff461d49cf93a2273c1f789ea8b0b16141d5536b8afe14ba4e8c3fb07f20fb44e853698a9e0d729b3c03503414d9623f848d12c53b2e7658c5b090e2a0a765c47f091a29aa717d3651c5e02c405a8eca9c5f38bc0598e66a6cb3ea475880af1dad4d8e9b4936326ce0dd49b25363a6d24d8c74f836d1d4d4da69b5936726d24d929b5d3631d394da69b3838720654d969b2904ea6cf0dec9b35085a10a0d9c1b190a0a10b42141bc907483b314fc0ec536787020da48385365870e0dbc81d5363a6c63acc1b38ea8a6c70de41b18eaca6c3140404e81a0a6bf1324284489b913614ba976c1a9036606bc4aa52eb8c8e4bac976534588ea4d129aec7fd0fb131b627984f718d942e685c8a81217211c4636535b8b8a14ba9acc4dd07424d5e91e8519030a062425f93558de2433a966c255011a0ffc966913290bb1c5442e5353811e0fdc2d883daa6a31814313534f8382031a9a6c09d037e47d294bc1b9252d4d2e0979346a69306ac0ab534783560562048c08f01221cec03953458e1a4b829a1c80f0f62444a9a0c5f904c54cfe12d80bca67b308c62b83f513b54cee5a983ed16714ce618c88c6a66f03542fe877282a7054c03b5335a642024a998c5fd051e098a990c38106ce0de4973cdcd1bbe32b256dc1b70e2a0c9488a8f20880f314c62c84c915b50d4620383510e5948c61fa808f036a48c405e4db38062013a210c429084232fc6d94e198d56437a6dfc653107a2052049c093068a36fa049c4fb09fe024c70c52878e1a14248c2d1850cb546968d283429bff0ae44ce4ddf89fe14046ff47338e661ee2049c09306ca377a922c4fb09fa2b7462a84c918b501b6036858b075534de0108d3721e932fe27d84ff0931024e27f850106fe0d6c0188cbe81230244049872ca3bf490c35749ff89f613f45318a65099227fa69bcd370f7908e604a82389c33126470c51758e7a142a8b6c5a70bd520ae38883ff22661cf641585e28e631cf439851558b5617aa8a9d1df0f5943f6017804ea1f713fc27e8ec0a1a7180c8ba4ec181ba106a6ffc03106b51ad638386b49bf7131c56a4df58d2e051416a4a3b85c20b7c51d4ddb8e1219fc9224dc98aee328629b8ca09b3b13cc26886190e8e461432b4d9185d645b26c6c71f0ce9361e39091d88e9b00a40ec40fb81f61cfe3a6873e9aeb1a2c25c4d6b80b601ca6afc4a1192a1c7c37f4d398276130264ac4a10c7212621cdc05b0aee0e6a419cc95029a20cc76090f29a6f1d4407c4d338c8a4b9a696c05b0aee434c1cd420f841e05041674d29845e3532686c32119b6195a685c28f1ad933be92e87390f4d33b60d4928699d30a3c6c24ce599ce205a671c00704c9336e3d888428ee709943ca877299a31c3c192405d81f61d343dc8342804f071c02e80270011332606e80fe998714a43134ca786220c4c1878b97173a0b845554bc18af216623ddc2df17810526664827d194e08cc13b8ce3029235b46768d750f7635aa0a4cce304ee332413f827d194e08cc0a48cd31b1208646928cd71a8105260a48cc319de08646748cd719d50526376858f0dea1b2466d81490f7633420a4c0f7061e08640a48d231a3a1a9c0f683191669052606885f7088a008407b8315061e1eec69f81ed045e33940a48afa99cb0c4c18a8af68f7732543dd883299b7336c6c882191a96335c6964ce384ee09fc6728d9d1b0e086469c8cd71ab133266648ce31b0a09dc6cd82191a6e355466bc31901ee07b418a830f045e2bea664c227199e09dc10d8cc901ee0c541878cd1199607b4117831915f532ee3dc90f4994f329c29c853519a6089c6e04ca7994e) (ReplayFast.packedGroup 6 0x2aeea4b82dd05c22aeaa4bcaf505b62f9a769ce87015e3b4aa4ac975138d524e30c848109a24aea9e5c4e70791196666d8658a5c34a9440151f7820a4f2c970510b89ae47da4d9c703091e442a4bac97512ee0b7c4d9549181b203faa47c65d08dd25d616e82e112e90d4e2d683529ffb06bc0d289768c973fec3258ffca12f3fe484d864d212d523617382d4a91706dc286410785f6041a06fc0df002d041e2d68106a3071bc48c19186a383470405c548981ce107aa32c2f306514956133946505a50d4e37886e906024952014c02906a546160da870d07f64612a43c1850a3152160de859aa907122c4f55333a9064ccc4af825312b1520e526896b04a2289aa31c49128c551ce75894731ff152061b78fee90b7176c42d547f85fe03f40b4547d86720f22a00c6f10dee5002a3dd4550556224247cc917055223e2a3cc33d06720f129e4cff91fca0d8c7f7529587f20fbc52c523f89aa4a52071c2e704ce083a06fc6fd0df6037c07151ef838247ba1c7d23f071d30560d893c8978b1c3c1904ac5958a2f1416f8c149d87408c2ea90209d6b3b0c2ed85d51d693b0e75985d91d8551de04e83e4a7731c343878c10a7531c3c9d453ab8de20874169904aa7431c3c9d54eaba8ee4e841c3836d1d554e8675e836f20fd42b69d085db0bb242b283ec1b7035606c44fd4c4da0b63aec1b4907c94e729cc23d8491090e3132539d3b914d211b4539504b8b0e08524e8c9d11d62412c1b4906ca8ef3ac484b837520d951d6758904b0702425aa39c1191e3151c62a783588183061c060546f98322b1c16f8bc6a3070c0431191828cbb506432e5443830e510a975ca4b034a2b12237c46f25d24baa031c0830189018637e86fb00c601840d0546d93220fb44c5546b806a0d728a5c62b0692452c2284b4b96aa11cc5a5546987da242aa33c36720dd4a4e0c292929b23099c6c89465831e0a82a31c48d090e3162a30c01101fd51661589458a86b03c426b8707090650d2a20c1872881517e15b8489289551762d39392a6170cfc9858948a7db13549f692faa8b7127428a532ba656196aa2cc703034a122407886192891489e0d29226858f06ac09693d70f460b1a412c26f1049515e3118610a32703c48c95455912a0ac447653e187da0d249f0850ca8a7151c2b653ff89a603c424181ad00860fec2839425100a05e49ff5451867a0f029f0d2c324551f3e04a83ed0f9d40fe81f93e0a89f06a4170882919b6509a17ac2f522794f0e0d293c3064151360c38518a89703c40d782e109ae20a49e1c7ab0f5e1d5c3b393c2a893040c31693fca88f061c23154458b4e0f02088c2a1053e04440f35443832e0322a20c197018d50fe0c2832aa87b0404233543b8b4e1b1a9c8c4d7272150e62df856e9b3b06c46ce42e982720ba4a1bc26705a550d60d28509100e20143ab876127874f0c091543389ee474433f94318fe22152a17c2770d9150b69c082df025a4ab2a15c5470ad1476e04a91daa6b717249ad542984de0b4aa13c7030c32195aa12c4d301e2141ca11d1b10241508637e86fb21ba03faa0fc1c322415076075828a8eef1ddc132541b84d60a7a089c46308be044c1ae5419867e0cec22f541780e20f12a0ac26b0541504e3e991da80f30aac03c541189ba1462a07c4dd0971503637486f70c4219ba9fdc1b1091e4fec9f988068cbb430c23246598cba1b5432c540b85c60ca2a04c2dd0d02501e30c86b0a80b138c25f5347a68e141a8c7c3ed08fe06ac269918ea807425c825836720d95006260818f08cd4dae081936aa7ff1d849a453df812a1f3e08587cea7231ac490bd21702ad4a5694a931ca46b0adc9c847cf869218cc3e75085820612343839234a0c73fec9ef8feca07f4214831836d207d1cc63988076a7b34f6432b53fda656195a9fdc48f0e1a14328c7d18f0a0d4fe613390f8a7ef0bd493746b5a52a1ad29fac10b089d4fce0818757107a049c0fe8078a7e3010496e5191a322142a588c103020a2c429f7c1b1035a26429f6d1270a114d1e89393468bbb157c2ee53eb89ba14523e7c7cf07b54fa637b86e90cdd4f9e248848718b94f9626a82e1271d4f8e1f981b127994f868429052a7bf0d9c7f053dd82060a5a8b5c4bf097204fc8b551e18e2a47843d9479b8e1a1e6a9edc62b08a14f66418883a8f3706c43cd53d78e2214329eac10302454f4e26f84bea29705fc1ed479ba5de123c3cd50b7a29642da08bd0dd022d4f461f78beea79f18b4158865aa79b1c449c4850c8ed71dac09140e381c606829e5d0e7024d402e35586a720150d4e2a28352a793123c38693c7824e439c32b52ff822a0a8a839c48d25fd414675a905106d241ca9e2c1b50916143486380b88e9b15143a648d5892223520bac1a905c220a20aec7f10f51056e0ad817302b904a632e88410eb60496094817502494f0e0bc8156a25b0d848968240a783130427753bf9326262c9dec3f313213cee15c8a4c806f00dc0f44e439e763a0c0f88e429e7707f40f78f3aa777286459882a916294ee623c848514c148be0d7922ea76f00b423353b594322d042418b52a767138c36353a7a74e2a1462e848318f94ec601d81e6a75f2fc41f68c10a1d318b48748c40a75b2fc41fa8c10a75706bc9d4c32119b6196a9d3d3a714fe120453353a7891e122462b53a58c5a)) (q (ReplayFast.packedGroup 6 0x6dc8f0554d862618ec37f50e9892243a29f8c3ff27e137fe0d680411bfd552e24893ceaa8b00ecaa255498ace14baaa3c7250b8214640c483e8aa8b155c1ae55438c821192aa0c5230add4ab609692ad249d54fe005809f2a7b07a487146078c16181c37f553b8c7a1bfc3058466aa7315340f450bb8d02493c85d86b0aa6f18042ff86feaa6b19fc26586aca40b095c0d983f1240954ce07e919c8cef1c7c33b534998de0b745ee4d7d85c24d226bccd7d1af2068231ac6370c6a14baa98c32502fe1eac3ab92c8988306cc1549291188154be39191668e9306cc3a4552d85b244f27ffcfff200e10bc7f2552b832e0fa23a4c749017954a612e947a8be31c942f853db820a11f49ed51d5a3aa446a964c1ad259154963889524aa4f1b7c2f15525836a0ffc2865523856e444aa90c63908c947ce8f98e671f6a0e047ca551daa3a2c0c4c98251166147ce8f9838906fa39822c1c5830755154e2a986feaa3f4dec2b4551daa3a09741298982aa3b2bec12a8988aa374a8412385cd28e1546600b919d005e091aa8bcb33132a09745ac514b8fd21f4c8a555158c061062a89c5250ad111e6315847927293b9e292946a9dc73b9c7cb8fb9088a3b8a026c04d005600c41f4460d87ee1832a88cb430abe2d02a87c55f0ac62d42a86c3032a1716b436755098312064403f947f0131541e12c85b107de178aa82c6f10dca17aa9e8c70b07f24f42a81c08502dd54068178f82a9571b9437794aaa9ff1894a7ec3010d9d49a638781b72226122c93454fb8de21b942f754f98ace448aa7bc7210b3553ce38f85f0a993152c2b654bd95122a5c1298a8ea65f151c99754ad85ba2a32a17c33b29e54bae15982a714652efe55e8bbf05be2fd2579ca8f166a0b7c58d4ac585ba2bca55bcab715894a4e3888707183147368e692928bbf158c2ef4f4183da07ec7a05063a0c64bac7f483631fe53d1e0f681fb1e8d20ce00e8832a1631314858541582ca33227fec1ad1ff94ee638593b8a7a71a2c9e948258d22209296ac71d25a94f7631f9414a7630ac49ee522b8b7648aa97fc64525fd1dce2ab93b081230154048435186660d420e5c1cb0ee5470e1fe91c2854b16b403186e906020d14a5e94c9295a49f437b939925d250bc02782a5006220fc87f54bd8de21ba42a394f7297a1b22a64d4ad00c653bc18086f10dd21bdc2d686c90d9a188ca6484df093a107c02793b780624edaa7bc5e728a553d615982b514d153ce2a7852ea9e31c3428454238362508aa77c00d009d53b6007804e9f430d8c7d054eb927a25142018932a0e341c48198371209d41c61be836520e1527ea4f914ea9d300c49b454e786ca0df41bb90709e47109c783843b08463c8aa72cbf9157e13245fb51d3824e474c18f54e389b2530e3fe87b6a3032be454482db15f53b7ea618edf23013b9ea718ee7087e3b72a71c44308823e72a70c24b04b22e12a6fc81f0a39537615a8a808187070406154db836222522a8c55103c952e6104948c974b2e941568a4aa39b52e412582591721178638891cd0bc1536658482db15154a4e9498b2ea317099c8c554d788e22d1a9c4c7112712142a7bcd44316613cae72e8f7903ee3caaa6ac0f1278550be37886e904fe50baa69cff91cfe0e1c80154d19ef23dbc1c08e5ca99f011c093533ba6760fbc1fc8b36a99b15942b18c5ca99715942b18a84a99318942504d0f80be343a77acafd1652094c5a04ef39dde3bd42178ef2a98f0eec36341e78aa2079aa62d4c5088a10c480054c59fd610cc7f154c3a30210cc2228f92a98317dc30f54bf880603c478b54bd8c4a15baa53d4a71f2252f473054a7a94e52f41b18e62a94f529c73254bd86de0dec7c754bba9760e141bb8e60a97739941bf8f90a68f06ac9a354b99822093c5b8544396420b6c54b529396a6094c58048cf919e4a4c48a824f11b54a4e12c824b11cd233e46788bd04a6231a7cccf991cca3eac1c08f909f333e641bc83871cc13e66734837b1f310326a21929301924d84a3552f9a5f239a473183671cc14be697c837507023e3aa5bc6f10dd21b24a5ac623230d4f5e16d93d6a2eb1c448ba4b4b969611e42458b46a9673f8473d83811ff54086810848b091a286a810ca1709222d5280ad0151d2e3a241bc8e8ea02b40541c383812021405680a837b204152c67d48e6706f63e52a44c60f2911529e1b48f9ea3e739a41bf8f989f4747cca588f9906c63e8a8f9cf911f3e0d9c7d5507da94e41f28a9c71322a647caa31d2c324e14f5e0968ceca5d7418c1bc836d1fbd41f683e92ea8cb31c3c32c8324a7a34f5c2af873c91f343bc47c5349825e13249a453afa75e0fe49e853e39216225448a93e31225515e37886f728ad4ba6974946314ca1214540547b8e260c92a2ac46508dd43bea3d82b728a93b7e8778edea9630db41bc8f8e9eaf036c07f4e599eae39641bd8f58a46f1c4491b54af836e1c54286911523d53bb608d8eeca95b1ba437b94ab8c4a19baa54c6250ce147c61d083e4905b20b48f854a7a0fa06bc0d48a02956f529c16e82e1156d529e5f182db15dd529604183c4a947082409c82ed05a95286340812d242d527e180820904de462aa4ec67f025e133c2555217a42e1acaa4dc083269d526606e8610a92f188c8a747a3a4b21e8c927548f88d2523a47cc8f91145) (ReplayFast.packedGroup 6 0x33149d4803f06de010c35489c9191e375c0e0854b01912d362788647225e076cab38cc109f218645a68bf5056e3314995836f242944be905871b0d16062ca1d951e969b13e42788a5f24161c6c345956f03161bfca2e951e84f301a4234956709f213d422b8b4d225e076c8bf91ef04f2524452b427983b613e427a8279186e52462b8856f0a96551a9aec2b316a109e6ab384f504f252449ae8cc4a923559c13c8cc109ea0dbc90a932b26bb0adc596532b8dc205dc0c086d92655485622184332aba375a8f7c46909ea33d46298a6317ee0adc662803f008648544eb517f80d2115c89781db169a11a4ab38cc109ea387c7078c530812298c5fb8ddd9c1a0adc2298cc506de3772897cb4d094143ae6ee83631b791026ab38cc126ba102471187db075e0edc3dc8dbd19c214e49c14279808e09e26c9c6e102ee1b6415b82530cb6336ca3d4cfb813a0fa25a6c06908ae0cf4ab38cc109f213d427884f3092a29dc6198c4f0746383c3358cfb18120c3c6a185c12a922d34303860921f22edc1568d77085636026a1c4f309ea31c41fe92fd13c533ee660956700d2115c27a84f3092a313c70784f918660e8c53b833d1a86278c04e8d9321d633ec6c050eb998210fc21583451b5a114ca2983e89c1f387c21f8dcf868a36f26c9c4f509e6125427c8c330b82447465d845b06aa31d429784f509e629dc23481810db24f745a692eb008e48bc3548d809a8713cc034845709ea125427c8c3314ee0cf42348cc103021b6405483fd008631c42e08cb7197631d4354922f19f70acc5a64cbb8e3e169c36394f90bd132de0288cb688af11a4ab38cc109f213d42788177030213dc2798c2918c6115c632931b2532551c2e0872513be2b7c1a38519031629b4623804301e204843ac87c3071a10bc21f8e0b0c0e1062640c2b70086331222bc4f709ea13cc63181db180213e461484692ace1b840bb845718ce0ff453689df056e48cc9d48cc518d200fc170929715bd115e27a84f309ee318c6c383fd13bd01a627c84f509ee13cc03483b50766115c6148c630a1e2ec463283fd23de277a5d8c4f509ee13e48728c2895ab44f4600445789f213dc27984dd074230aa13cc2b9198901ae6e1842f1c1d01a61d680690766370c13c84f509e6115c03595671b7a12542b8445780d2559c1d68dbd04f255b419e8457092a15bc2a58da106de327c96f8051223a0eaa22bd5671b7a13e427a84f31866170422b85670941115e2978c8909ea13c42798b4d0ade19ac53b86091ade43e41568bb680d7350c638406984f255b4ab38bb100d2064403583ab08ae12541b18ad507d22f4c6ee4ad589ea330413c8457092a55b45d8806900d60dec27483b3075611a4ab3845306aa320456a8a6318a632ec6628569056e45fc5fb4c81888a10bca488cfa88af09e4ab68bb100d201ac1d581911902114c1f485c12ace115a640c2792ada2ec4034806b075606440c7833d198231541f4845906aa13cc27a819309e2313c6408445085e057c67d4bb184f20cf466084f909ea13c427981870312062c2888c33176231541f4845906aa313c222842f19f605846404cc58dc205dc0c086d921d53206277912f0941315637b83dd08cd2ec6ab3827909f213d427985111866062422983e90b82115e1b194531bb901a613c956d198213e427a84f109e62ec422b8c55075630cc60f806909d211146648c81034131565d8845318aa067437e83e898ab2ec422b84f103424d84052845300960d8c1bd8ca29763331413c956d067a559c66084f909ea13c42798ad5085e38346458c55186655bc1d28bb12186119a62ac33d092a13a4a3083ab2ade2ec4233819707d22f4e2e0942a9763116c1ef81a095ab03ac261846909ea05f40bb81810db213cc627849509d2139c5318c5315aa31541bd81210eaa1d6c3b0884102ae552c16f8bb127f22f4a662ccc10a720ed46c9842f08121f6c3dc90f50686007c6624d9384f232ec66084f509e633ec2228c4f092a0d8c8e28dce99eb13e427a8c1e9977559c6608e0d1a0a10bc20487db197509e6ab69567198209e467a4cbd86f632f213cc4b5095e0cf427c84f109e60ecc26e84e30742308461f8445085e18647068e0f191633ec61e956f0d4e19ac6c9937b04f218442974cf5896a12bcab6833d2ace330427c84f109e60eb41d984dd09c60e846de8c891b5a370c6108c3f08661a9cab7861919ea362c61e82790cd61844ab8d37b0a5d55be2a4863d0a5d55b61d38cc109f213d427983a3186612542738c1f2ad730dc30c8c38aad30d146d85567868a0de41c38c9f06da36cc6d0556586da3682ab1c387193d55866c5828319e9340e3ff84da887b340c21e8e128afb10d42218d00873f13e427a805f0afa0e7a3fcc3970ff25562aafc35926e232cc2298caeaabb382c2298e12aab7003407f4de389f213d46f1555989ea13ccaac440989ea13dc2fb8408a6bb13d427b85f70856556c9ae8408aab713d427986a5085613626a1c5d91a85555e27a84f7085e17dcaab880caab31a9426c5557a37e10221cbc4f909ea15dc1cb4de380b60e626e3c14f09b5102e27a84f701a2102a3fcc7bf0ff133066e3955719820d8c6d98de2aaaf0dec6e3c3451b8d098e2fe8262aa1b13b4a8655558e3a0ca2aa9c5770739554626a82e12445553e388850aa3c3)))) (q (q (q (ReplayFast.packedGroup 6 0x32627984f509f230cc27b8c6300d2065caa184650dee18f41f1806b874614ba034c4f909ea13dc279806900d6050c6318c330192114c1f194770b82278c1fe8c70819301a403584f909ea13cc0a18c330192330422d90cf013a13d427989e3068a29dc0218051195e10bc64f47379c1a10bc6e7445b89e6050c03584f500d213dc63184f91866104c1ab845b1286032466086fd0b8231c41fe89e30eaa4d8439b813715c91cde27a84f300d6050c27c8c330b8231c41fe89e3019233040a387368eab06e439bc2a509ea13cc5728c7509de135c90a441387c60f9437b819708cd0b5625984f709e6138c637414380d61264034841305aa09e419d8bcd05aa01a420982790de204fe2608357027e050c19d8016882701a403582d5067e1264229841326b60f8a2c3c3e328ee17044f083fd18d512ee1f183e50de21cda259c4b909761bc495742d5819201ac0349567198213e427b84f3185624843e18c3f0c3230f431c82d522fe12cc25c84bb096e063c2a5846689673304ab384f709e613e40358c2b01921f0c61f8619187a0b548bf8a5900d211a4209834509f213cc8fc8bd1124212cc56792090d2655244e78081078512ce26b875485ab13e4279806b09ee30ac66080c90f8630fc30c8c3d14b218e4490806908d2559c278817d0db2130c5c584530966104c258834509ca2b3c3aa8bd106222eb461d89cf21d619ac9bd910f0a5e4d7c8a7858725fa0f145bd82d517de01c416c825319d92eb68c38d5e8eab03c43aa4b8b898613e4279806b01921f0c61f8a5900d211a42728acf01e22d345e883450ea92d360a292288eab05f40bb818105be055c3aa91d68f8701ac03495671982138c34584b9097e064c27b84f309f230ac20984550d162484278917f094219ac363935f0dfd1d664968c5b179a1a2c9ad841308af138c25c438d89ea037e2798c4e819301ac27a84f3189e01ac27c84f3184201a406480df07c60cec5e640df8b821bc437b806900d60324279892d18ae4d6c1fe841313b250042608611013a0d5c0c2814301bd032603584f709e63122035c06909f213dc0358457071a03249ac8c1c871b0e3427c84f726b230c2064c0c90e42115c93f806b00d211a427c84f70eb206140c381890a22070c25f84bb0dde1bc420e90cf054229545658beb175a0aa4a25475988ae032439094108eab0decab0445781921c8403580690dba13e427a817d02ee1b6427b8c29188e29b486d8b8b08ae13a4261851109ce2b7c63480f1223e3004170910b242e1d842c787a917620c8c1298c64871b1c6c64440c980d6330406484dd09ea13dc63384e7188e186463440c980d6115c034935700d247e40ed806b08d2559c37084f902ee13dc6178bcf17d6295415b93a9198a0b740218c312466272a035d56719821254064806b1c1e15c466084950192559c234806917a632040358e0f071a323c27c92990e4a14640c292b7097e12ec3498453169a2b4c62284d7068a36dc1b18dd6871b433c1f1818906aa1464392856880d73204660956708d201a424a80c917a613d428784dd09d2323c86d83e707c60d1c229806b0c3232dc53e8aeb01e24cac15b8171181d01aeab38cc109ea05f40bb818118f629ec57489e701e20ff40218c7702421d543ac87610f86442c1c686a7068216ac0354c819982559c2348069092a03245e984f50dd246ac6408e0f0a22137464790db0b8232dc63b8a7b15d20ff407889e71a0a0274a104cb7aace330427a861914fa2e3c63c8d9307fa303c9c589e8991f13e427a956a9903151c2b74bd389e2139c919920b03b6383c0c4912f19022f4c8674c8189f213d44e68c3714ae32045f64c8989be521c9e94bcd87c6433c2298355032212dc2604279a8020f8a064c0c90a1e144427a827909ba4e2c96c868f93ae0ff462844b78d1e1a4c297427981921254ab384dd23dd032624a956709f2076c8f780c926b23092064d56708d212540ed806923de47e437084f902ee4d645f48a53179a0adc66293a900860b744e49233184d01a60349567198213e427b82790742032425b8e0f183912de27c84f7019209e41d0956700d212dc6448c2f09e630ac0ed8beb08d2330437084f102ee44bc6188a55056e33149d4837b0d4e36dc1d78e20991313dc27984f91856361c52a89cb008632da25bc4f709e613e413c83a1019230ac034833d2ace330425b87211b0e307493f89cb15960ff426b8c2d1862517465d44b789ee13e42798c2b03b62fac23486e109e205dc617912f14aa30c415b86a92751102615b932a819309e41d08069198213e427880c90812322424a912f184a311425b843f09ae1aa41a28ad305fe362a25bc0c909f209e41d08c89092a309420483a700d233042788c8f1bba382c25b87250ae1322620480c904f20e841d38069198213e427884f3187a19ac6108c89191e12dc90ace0b1bbb10bc1a28db6896f0cf425b4c8989f213cc13c83a1019230f461084090cd60e9c19e8cc109e210fc2158345191236b425bc4b7082655c2204c0c904f20e840349567198245fc27c84951c1e3092064c279074201a42349567198213e40648e1f22fe076c7078be914a610246ee517f89f213cc7078c208193032432384a08193191c13c83a1074e01a419e84692ace330437084f909e205dc0ed912f169a309c5f48a53056e) (ReplayFast.packedGroup 6 0x14c0cb83e108ce01a4301819123fe189a029c0c3217a030c378805323e2114c1ee813e886b0de4ab14411a78e0e1c9d0412789ae4aac88540c38186049c1f3d0cf07ca0e662e2942e85ab17241aa83e882e343ac1bc9564824f030c19e81270a260fa20a1cd8306f235ba093c33d26b5030e02980690286188403484f10186049c0b89536824f13d42798c7300d2180c2e083dd18aa50ac63b81870a320eb4a8790ea81871b640c0817709ea1b8403486030c0a11a430984f1018612840b895370b820f7462a942b1a66061c28c812727fa29e42af83ad21d5049e09382b705622e8c5dc938b07fa26b20b8c6030c0a17d427a84f701ee322c64280d508221f7c64387952661030e27a80690c0a11a425080c3024e01a43018d77086210b46b783ad1b01049e87c8a31055629249c5817112ce0ff453c40c389ea03c406182b7056243e45d19167155d030e03486130dc213d40bb81810db2195c420875b024e4b2401f91ab12fa47641da80c28287014c86785c100d24cbc27a84f3028631c424a8069265e0b54089c0690c0618142fa811285ab01a4997814309ea31dc2b28b4e828701a430186050bea044c2e983790bb60b541a28d5d028613d427b8da51b5a335406a84110f1a378a0a1c4f509ee050c1de8da51b5a349c06a84110f1a0e7a16ac3451b85050e1108d56822713d427b8deb1ace383406a84110fb21f1c1cb839f1bc6388c69a822119c1014e03484f909ea13dc279811305aa1bdc2e681430bea181430183e708c60f740c781870b3629dc2438de91c12359406a84110fb21f1c1cf83991bc634c402993ab19bd0b5603484f1219e0fa416a8355067a01aa089c11321790b56a9b86030bfe0664231411380d2044c30181438dee50649ad41138dee117c1f340c981060f0a034c0690192044c9f580c9022613741a280690192044c16a87250dca330427c8517030a070425f814318460ff44e444178a4a0d542c342d582264d640644143828610e421a84251b6e12bc6d641439b6210bc21f8e09095e384a089c069082a044c2a583450285044e27984f905aa13dc61580691982105c0898639187a13cc27c8c21068a1214704842f1b61105e9b8806908020d1420b955f06f636c22c3d35b07c60fa41d481972a8614ba16ac06905aa10561a2835786ae36c41b18dd286af0dac1bb8da085ab03241d083450286161c1ab82d508ba032420a833f00d21a2486780a1002d1a2637485c10ce250aa2c3c0c900d20e842c383450286152c663866c8b0f13dc279858685ab03241d082d48cdb105c6d8837b1965105e1c28377193d0b5627b84f3082e03240348cc105aa19b42608191219e1bdc3748c490c3219c4636466d819213dc27984171276559c66086f1096e0f8c2a58737189111860c7819726aa130220bc0c900d20f9c20b86f708bf1bc41ee931108c5105e0648417032e42f220bc06907ce032423186ef217a0f7e0c883df09810f9e230845f032e1bdc1f440c9998201a406483e7082d18f615890e8887b1ba4338441789ea13cc6278a77090e3824217956887cf01a427a817d02ee060427b851b087a0f9c6008c69082e319ca7b81c1037a29b44ef8adf188e121c078804305c2475c885441789ee13d421e83e718d2330430c8c4687cf10f406480692ace330420b83e70676116c64783550cda1cdc2b493170b82061c8678463074655ba22dd4f70c72511a20bc45b00d2032423181870b361c9437494f70a2e065c22f843d1982105c1aa90cf0ad20eb40a1445b80d213e427a86e70dee166c0c4845b219e307a22dc06901921b9c2cd818708c20cec32086390c7a10f422d8cc08c0f4a14190457d856e1244995445b80d6105a21ec06908131c6c273851487cf146c27c84f507ce061c0c481bd08ca548437b83e9183e2fb461b8a57159a03c4244840887cf53dc2cd86e70dd21c6c232952b082d050e03480e5aace10f2064c0c90cda01a4ab38cc109e2050c9cc93192466070437486ed0e42145c0728417083e0f9c29283ad0ad210f670b83771b79050e0648069198213d40a185150e421c9438d857c82870324336806909f213d427884e908b6166c0c58143087a295c5668c1f090e03c46648d00887b170430341438286032403484f509ee1a2421e8c648d1301a427a84f707fa277c21ec6392611050e064806908b6166c0c584e70cda330427a84f1082e050c1fe86070b8210f2303c33f0c0e0fa486784190a270d54035445b8192139c33680692ace330427a84f10dd21bb439085130e4a105c0a180e507d2433c1fe841b06aa31442b4845a8cdb01a466084f5031253dc2cd87250e36105c04e857d82860ff421ecc5118ee186463c441789f213d46478c1e8287275c4f3861913d103260348cc109f213d427b84f318c630cc064835706aa11740a1819d013a02841ef89e307fa31c41a284f309ea13dc631833f09e2005c20b80dd0a5e313c2be859f0d1210f41e2808509dd050e27c84f509e630cc0a190cf09ee318c064835506ae0cfc1d183a50a5e105c00b445b9c1e385c1d684391b79050e27a84f309ee318c064845d09f230cc03495670dd217042e68c71171a313c0a1942b1a86302453b8253090e353a0a1c4f509e619b470b848518e5032627984f509f230cc19f80692ace03241f485c114ee313c24394531c2d)) (q (ReplayFast.packedGroup 6 0x20e441d879710621abc14bc2d905c20b745728bdf216a0ba412f8297176d0e6627a84f309ee318c0358647009a01a42e783fd0abe1cac4f186bd013a388c16a8568871b01a430986e102ee1b642e985d908bd0c8e02680c38e3601ac32380c280d70134035872907320c8a035c04d071a014c37484f509e6250c639871f18e20ff44f1809d05aa01ac867439989ea1c84606935d14f50e3627a84f709e6318c3908c668647043c02686ed0dd21b9403484f509e213cc63986670cbe360c1c18d7a84f3070428b410f809a1c8438d80c380a6189c0344053809a01a430984f50c0a014c08787210e4a1c6c394827908d2030c344832318f631dc53d8c0d07fa4d744f3944b23fa2ba2191c10f04f201a4309804d0c0a014c390871b0e5211a406184f5064643e41c682b7055628c21c6ca4905622e8a191c04d021e1c6c390806904f2184c30280530e5211a406186890e4a14942b4850f0dc213d40bb81810db2195c420875b064629249fe93c7259203c401f89bf252e2b0a191c60309ea0e3463c832314f90e3637086d90c26195c42187b102ee2f1416c83250c0613d4a2782dd071a20948a08ae70412094c552438d89ea28fc5f083238abe15f4706842d1c3d030e37084f502ee1b6427b8c691802319c1c680c31a1909e6026810f0e4a1c84029827906450e3627a84f705b20b8416e8adf216a2f6a1aac6b124862f12191c4f709ea149453684f709ea319463385690922157c70b4279809a043c392872100d2180c29286e90dce118c2b48187032e145c86783ad01c9043e02980690c0614b402686ed0dd21b9c27a84f709e6318c0e18463031e061c0cb810f14ee433c1d2827909ea13c42798c4f090e457c659427989ea13cc01f80430cda278c1d880c08387013403481138cce1282029c0690c06013437486e50742014a06fd2430645014e1f183df219d013603486dd02ee13cc029804d03860d5426180df0c02180c2ff827908260e3469c8b4d08c20f7c23190cf0eb2170456b8bd518ae4cbc16f83fd022627642af85db0ba6316492492fd17f109e6026805309ea13cc1d08c4e81bf070c06f827907324d6c1d08bcc8733070c06f827909e20e6213cc33f067a0cec13c4399a6b6105c2c384b70a5e0ea4867819d08ba1bfa06fc04d01bd0d56026835501bf13d402980de86ab070c03483a1096612ec19f860306aa0e6425b92b08387013427b84f300a63122026c5c90386014c03484f509e217a4054804d092a4d64273868f0d120c3c22c404da6b217a4054805309ea013434745e980a613d439b93990bd11cde02984f526b2275c9c5868989ea12546298a6308d201a430986e102ee060436c8bf723de0adc1c393c68387014c27a91d9038617a69ac89d68387172428a849508d2076c02980690c261b8427a817703021b649ac8bf714c6314c02181c28b93014c27a84f726b2311a0e1c2b7278d030e27a84f718020adc53640538186014c2e4864728b6070c27385c8838713dc0e180530b9213d49ac8c68838717249ac81c28b370aaca2741c380d2030c323862726a2172402986130dc21b7427a84f10db213dc8d585e909ae070c2cd84690e6e54dc2e08c650d120ff4600938b13bd1cde37084f509ee0c3c18980f7190a30045da828f289d049ea9681268d130b848a2884f107a1a220e1c4f509ee070c600945f14d917a627a84f726b22b7a2e4c0c30c8e014c03485c90bd21cda3aac6270c02180c9ba473789ee13cc27a8c6307421e4c25946898abe194a2f4c0c30c8e01a42e4805309ee13cc63784f518c6184c36e817d02ee1b643138603074213945a68ae117ba0b7c0938a6e8b9313d427984f700a6318c03484e309ea13cc27b8c630d160e848b58603096517160a2869705a5030e06184f300a613dc5378053018631b403484f709e61724570893b09ea318c30986dd02ee1b6431286212a5e31bc9ad8c030b8a17a442987b110520acc5a345e98d621abc261858f07420d141e045c589ee13cc49d84f518c60b642e293488b9313dc279893b09ea318c30986dd02fa05dc36c86250c4231bc9ad812705b20b7c5ee85c59bea084431a910e81874d6406145138d16137c37f83e1831614620b8c2e1024d030e02984f509ee319c5368487018652149cc8adf13be03c40218d0122f232ca061c4f500a613dc53680690c261b740be81770db219a406189df235648cc56f8c69024e0b641708ad48187014c27a84f707fa31942e0915480a701a427a84f100a606240ce809d01860f840b8859b092a14644f383fd09ce31dc22cc5c12a6e189a0b8c06909ea13c4279894313c631cc31c83fd18e21704a9b86ff009a19a42f485810a5e0d540b883af07c501361a285c1009a19b21f0c0c300a60f840ce84f100d213d4279809d13c60ff463885c12a6e191c8f3862687c3191c029818900d214641f08459075a139c3c9841288b30f8402980a5013a116428983630096328a289c04b193d11661bd836f1b410f8602981890b361464323819d00d213c41f084592a6e1bfc35c8626886b10d465e8dbc88bf0c9466d865488bb1bbc22e83de87bb206488140c38186014c0c891ff033a13c403495370c4e030c1d083e300a6067427880692a6e18e437f869306aa0cec29740c380a6065c03486f707c21194061813f8cd20d140b840c38dee) (ReplayFast.packedGroup 6 0x50a217cc1bb05f20c9a259c63b0ce912c6246850c88c709542d987112a4a0ffc39e441989621062230d4c51de5117ea448d3288bb04940d7929088b30bfc986426381aa098a08bc117034111561e18583079110d615a8f3a882f2a141598c16852f0a5c81b44158a4615a2208d2bf0ee64bfa1efc63b054109a6134829c8753461c2f541d183a21cb20e7c0f706220c4c54681cf1555074e07b831106260c546a081d31a4a0f7c1d48cd30292356c11184151b110ea66a080f7082e074c69284111b8235041ef937d0efa1f2c07b874d1b3e074c69284111b8235041ef937d21b220642bc86fd220e0ea46dd41d38822370437a86ed062a08640e98435042e362422a82891b8a1b243538b0688ab0b64188818b03260c541878169230110d66a080f7082f07b46b641d38822350407b86fd0dda0c4c18781d30496093c0e785ef174d074e2088dc10432334c9968d410dea1bb418781d304aa094410b8d89082e20743a0843519e60a249948dc4886b00740a68076882f10446e08219062a0c446898da30aee085c6c4818b03260c3c86b851d1b8a1a6c144816915e5074e2088dc10432334c10b8d89082e074c6ad441786220c4c118827f04fa36ac6e2883319e5074e20b82171b120c541888d131b4610446e08577066a03dc0e386f50dda0c4c21a82891b8a1b242fc86a72212074c58c44359b120c541888d131b4610446e0821919a64cb42bb83351a8203dc0e3818b03260c4c1878cf302d20074067814d1ad61cec3a1872d103e07442ca82531559105e10b8d890432334c2088dc11a82062c0c9830f0a6a37141448cf302d235b40a68319151d104620882d91a82062c0c98315061e086c1138d2507be334c20b8d5b04fa33cc0b4814d153e0c646b6441781ee0c441898315082b0af46858b5e882308946c443df81ee08bc69243a98a9615b42b7871f0bdd0e86334856e873306bc0d98968871b16ec9ef4359833e13ec0c685010719031e0638358871b031c4e743598bde273a1a9c353068a36e21abc73f01f1050e27f850102850d4e2808df926420d8c1bd80931bb2459465c42f58e0e1ad214bd081085e41da140c0d1086617dc207417d82fa3bac2178ee882fb11142188fc8827f13540d592ba824f549488a9528824304ec0de84e102d5044e26588568187010c090406b8daa1b4c201844f09561fc43f24069862a172c37f404d89ee1b640c0817702fa13d427c86dd0dc201a4309804d00d6044c09f8c2919ea125452b8c3705022b3406182b717da076c093913d0d8a30e2140c4f9027e013427a806b05020bd45f6428180d6044c27b84f5009a13e409f8c29092a01a461b8a57123e11a430986e102ee060436c82b7278e010c4e681c3aa12456209fc06b09ba076c089804d00d2184c37084f909e205dc0c086d90386125409f8a4317e62fa41a98abd018603c41588b9f0c8a43e49fc827b050233c45df871b052d0d4e03584dd0226070c24a835300d104fe03581130386125426e8069027e0d4e2758754827f01ac08981c3092a13740ed804d00d2184c37086dd09f205f40bb81810db20d4c1ab8c2515a604fc52e435780d6044c26e8469009a01a430986e109f205dc0c086d906ae27f415b93c7007e010c031897886af01ac089849503b611a402680690c261b8427c817703021b641ab8a53184e0adc170841086af184c37086dd09f205f40bb81810db204fc52f82e10b36135c5168d9702e309ec87c413f82e204fa1a9c06b0226070c278871b241606140728455052f0d4c28941c380d613740ed8113009a01a430986dd09f205f40bb86d909ee247460e8beb093a1c846c38669235629544e58acb07fa05c46168c31296a45b20a1c54b06b104fe6138c4517ea0adc061411380d601a40a184dd027e145c28a81850e421e4c089414380d201ac02686dd09f213d40be81770db2050c60f851b17da184c27384e918722b340b88a56828713e402684f500d6146c5f680690c261b740bb86d90a2e4dcc28a81c114ae2b3439087250e36273461b8c351872097415b82e1064a0e348ef413f8e36137c28a4113897a1b9428a40e589be17ca035c34500d601a4072810f8cd21282072c34500d601a408980e5009a0d1427984f9086a53a4aa284f718564bfc0a18a59175e0aa45f7938b248e273a072c415094204fc03440c381e212249fe406b809a19b4072916506ad014ea6184da809b0134087806b00a61bb437486e500d213c4279923d074248e435f90cf0c4e070c0c8809d0e46197c14b80c318fe0ff44f7429798ae0ff44ec40c389e6043c02683230dca01a430986dd02fa05dc36c80c301d60a04143939105a62ada061c4f3021e0c8c061829686472bb41fe897e8187030c0788d010706341214bca7f07fa25a20e1c71f0e32189a061c10f038501ae02680c309e613d4026806b052e13dc631806914ee0adc1588c09176e1c9c87c8c7104f60ff44f181bf837e0c9a14bc32300d6013427a84f307320a5c63a871d0e3230241c68c70852f01ac1ef88430f6220e43cb8323009a1b9427a8177030213cc1d48c09052e2f121d4c04d09ea13cc3938c7107fa105a1ccc06b07be0c8c02680690c261b7427a81810db213cc1d48c7107fa0e6420bd34d13c50ea638c872718ea0ea460443df80d2184c37086d90cae0e0c32a43a98dca))) (q (q (ReplayFast.packedGroup 6 0x4ada41dc7f5116120de19d833d0b5e16c41f5891a8da30cec19e808d011e1b42412c33b067e040c08287de903b097c13393b111e11fd604287e586720cf41e147df91e234cc49446d192361b4447043a98a4a159c1d447cb8c760a7c8cf81108f87186424494488f3b06c44d9879d27611e4617984ea8f1b2bd415c8a06881f46fc207478b85ba524a360c5ab0ced1aee36086bb0dfd16062c08b528f0b0b7498e4781891615941c7477d89aa06ac907477b838253da2c0c99104aa2c022bfc57f0b021bfa3adc48f02060ac49714759a7ca25c23aaca0904aa255a336c66d04b609644af47418b4a14ba39fc9f304ae306239ec25913791cde12b8c108e530bfc0b746898d122862391cad917f6315c9f28c5e8dc31b9430846dd895e13ba369d46f0da62ae41708be48da70b6c56246b596720fd45a946af83121ba4122469da2061dec3c5468f8e425212344c96b04ae2932336c957141e097450c465f8dee1ba433a4655949e096450d4631aa2e18c412d8259138918c64f88257182d18be4ed8b4104ae2fea30ec25b04ba2ca2306d02f1d8508165828255132907667f184251fd50016117857903b2001410245dda286007c94e45998166053403a4543a1b20f722a0d4e116da093c5fd45298a52093412589bc8a532db412b899e83af14a40eb453b906e14ec126824b138514ee4d2825716e513c603d9460873b13c45224351857a338c10343058ee61de48e390f906c10b162b1871107f212348ea4203895e52220ebc20d146d075613f90f883a30a0c11541cf83d2458401982448333180c257841e82db40b4222901282d70ac424885dc82a716643bd913e826304b416f815881f303e44cb825d166903e612c825b138d01ce117937c804f02140b64003800604c46b140038006074c07b81990dea0674376818b03260c4c37c830f004e365403982891c3a35e4338828f02a60ee470d86c90d4e03e20a9c0f70316064c0cc819d00e635e414786f90dda0a243388e1d004e365437a8313061e384436586a901f32ef45d582b7147101ce0138d9501ee071c37a83110dda062c0c98313062a33fc06780f91c2205ac0a881531a5e344c10d82191bce386c3668cdd066a016c355801d00e62acc55481d10e75054e07b8311062a054a07cc00303a60eec07c41539a9a0af41178a9c81f333fc0138d9519ba05340c5819302d203dc0cc8311033a0c4c1878d79051e27dc55682b329b101ce02d8152804f06640ce86ed0316064c18986f9061e0a1407c40038006386c11281311ac601cc67f802700e2000c70d821b1a5e0c440c58193062a36540b4814d057a073c54e413183320674376818b03260c4c37c830f04fe03e66bc8671107d01ce0018e1b043634bc1418d95033206740c581931af2335c6a640278006386c1138cdc804b10fc9c1400380063874012827f1ac500960018e1d004a34bc01387810f220a146ca82bd01ee06640ce818b03260a2467f8d79019e0a3c1304027804a34bc0018e1d004e0a146ca40278af203dc15e8d29040500960018e1d0316064c0138073004a0864144816880e7007c10c8cdc804b000c70e8289004e365418a83111a26379c67f80cf043215dc19880f7038e067466e805b029a01dc39d87430f7e1cb440f839d0046009486f8e19094632c434d8e1109de4d3c025402780060a1470e4003800610bc70382331ac6111467f843f1c22184c2c780f703321bd40ce86ed0316064c14186c91b2a009c66e821902ca34bc15e8d79051e329a013c003088a33fc2178e070506365435382331ac614dc0138de71a2a34bc5e0877b2299009e001844519fe10bc70382831b2a007c35386f50b1e1bb430986c90466358c2fc8537066203dc0e38199033a062c0c983130aee016c86f8d2d221220741e5853b0a8a1d046bc8dd126e201cc1478cb1008628e2001c53706620c4418a80031a5e344c6f385770432337400f914300b61ed43de87b90f7e1d44410839d07360f2c0138cff0fae15dc07b81c7191a0c140988d630466381c2fb80d1081a530425383510a42187407c862b27b61a8c2a08d108263032c0e385f9019e148439681d72681009e07b81c7191a0c1413e8d630bf214842a2853f0a8615046e88e1522ca32c4012800901aa04c430e861f0e061a743529241102d000e00185790a6e323407b830519fe0b148a1802703aa358a162ccff0af214dc1a08c8d01ee0c140a48d6321ea009e06785f900420cc40e387b50f7a1ee406585210ea2009c410934104ca15043fa80f90c3a187c09682c5034a4e7a001c53701ee18bc1a18d4d045e000c86c88190c1918be3db881b0c1b15e486b82831b2907562bc853706820cc407b81c704fa08cc0a48cff1c0e007c02c914301a217dc3da872d21b214840ea937c8c0b13fc93945ff8ade46b22f9c7250bd316ac2f745db81364d3c392931b077e17ba2e4c09b2935166e3cf84d50d0204b492782df263e4c7486a92fb0c5e18c43c245959e923d9415e8f6c8b0f0b9c9bc45838e161eac3d6883d104e549c32d457d8616040c3b7451b831e0b4a28bc709025e133c6764513811e1832287c72328c913c617984f114d21436391832883ef07cc0fb865a89e30bcc278913d14c913c6509864725e2258c281805109424ba41fd80451d6113ae393832889bf0fd492c44bd8d22) (ReplayFast.packedGroup 6 0xce419e83c1034622b42718911025e134c0d588bd12160fb451689e31009137e24c82fd992a119a146c339067a52920d1d211015502b615291ec81571d2c0d180ab0f224b5417e88bd051a0be445788bb116e1c1405688a6851b0be444540ad835a096c04785b1238502ae3a581a305fa130c3f284df01564a0445e833b067e0cb40568927121223ec4a6808f061204b4699879107ea25044a8871122e102b617988bd015a0b7c146879122f62324491804104b6397a146c0ad025a0c2419682f3034e13e4047828d0e3a1e4439c88cd12961d1402083f7267d0a3616f8681034e0fd43be92590f46163c40282010ec208ac0388130815b0cb494081a7117a23fc482808f0f220fd4460890725524962055c4df25020bf40d384c3117a0cf419f830b02060bcc1968875015623fc48284f9011e0fd492c88030e7204ac097890309821b94a3240ab82060c2c0d384c3117a04b416f828d12421c1c44190bf27da02ac0568f829107120c48d428d85be04b4081830b051a069c007852709f2023c2be87390306214c3af87a10262493c03882010456163c0f4931d21c21c14383894a90eb0bcc0d389271212253427c808f025a15f4407913309d6254226fc2fd117a137c047889689bf22f443a928105fa069c26184df114a2244449868105be04b4179832d0f220ca444f88a10dce4b8489944df917a21d494084df025a224a43ac4f9112d137e45e8875101e225c452832d09be227a43ac30b034e1dbc080810b0a5a14ac293833b067e226c23386e728c921b644e8b4d11251f9696a874a8e3b0cec19f8103020a17fe47a8d3312750bf617e832d11050bf617e88850e4e43b217ec2fd0a1e221a17ec71109860be443681ab117a21ec1f9850b101616c427c833b067e4a0443b830905fa205c316862b08eb21d4699887e85fb0cf419f86790d021a1444488810e3a0beca1f84c0859b1c34245850483471d2c2ff87e50e4e459c43682cd110e1f940d1886b10e20ae419d833f1a6621fc082832d110611d438688bd10f60cf496c8185256e2204264812f1fe23fdc6bf83d3217d068e16688870fca0cb4441887505fa222496c81a3031206ec871886d10d6073497a89b285fb0b3444387e505fa297c436888105ee0cb4441870d24da062443590e3091e073497a90b8859b1f94166800f0a4e4b640c4953c859b1c9c2e183150a5a14ac31d9121065206140c38189031a4adc1ef91c90dfe0bdc16686988fcb1f949b6800f06720cec02593628fcb22f4a0f887d110a21ec1f788830fca134c262886d108222023f2c9ad06720cec19f9095209a42448378367085e4274087909e8bff1d2c17c85fe8f0f254448489271292254c45288fb0b621c2c184813309f2023c34281ad273917fe3a588bd0a5a14ac3f28071250229ec1968a7d14ee4b5434c878714b20d4c54685c30e4e17fc275954d043a2ea48704787a5aa2a94534893711ae0ce419f917b114a01043c34aa58a5a143c3134a798b5a0f02534ca69129929de53b821d14f117fe29387270b5617fa546c1a7151a04c4460890511fe241c12d92ce951b069c3b28761218a201492c88cd1242252c047825b017529f619c833d078216ac53e894b07ee248253ec3f507fe248a53dc8bd115e1f9419c833d114e0f04038858f0b56076c45b88b504b644d253cc33d067e4adc25c81910de2091253bc33d067e4adc25c8a6d830a1b941954a69899225222efc5df008a449252fc33d067e35d252ec5b924b1296652c84cf09aa250a52cc8b5098e22ca52bca5709ae13544964a579162134445a4a558fee1da44f04a4f8c725062524c33b067e18b43158a3191da34cc487474b8e9616ac5184a4589ca244448686192a6928fe04283c494631d2c29385ed0cee15ba516c4c30a0e27f623f890c93cf0ce419e85ab07811d2e3a588c693c71d84945889493c3442c44a49df89c221024e6c48b27a1272e31c849528311d2e45e890b122a16c443c808f04b61d2c48c870513be470a3a5c74b0fab115c488474ba2f621e4022891504b622f448583f7011e272c48989cd240e1f543a580bd13bf06b444a49cd922a149c19f84e70ada158c75f84a51d71272e12d8457122206d405e90c5101244cc262890c88af0cf419f868b08ad26fe2728840917b173445e497d91fa19fc5a68910917b0cec19e80a707d5210e4218257049621ca421c87104a222f2216c843107610b4937897d137e26b40078339067612640278c4c937f25fc4be833b067e34cc4e586392832119c0c789bf0cd20cec19c89cd26c5275e19d833d0b820faa4e6c00f261a012a4dfc00f06720cec19f89cd137e420c1b4804f0f0d273619c833f202653b43c38ba91fce3d0c7cb81f3267126fe19d833f085e26fa4e5c9ad12fa14b419c833f0c4e1284851905b085e42aa4dfd07906c642424d6c47f090e227a4bfc5a7067251424bec84106720cf44be8943099651144a6497d90820ce419e84d1098a25242d38085078d10b6421842d107525e62e083e2885b22d419c833d085a1344a2288ba885b22d419d801501fe10b488e88af07da0ce4826833f1e3610c4848442d9116003c19c886d009610b2421c83b002a003c19c931b249621b4025888b01fe10b60218843085a3a942188e3c885b10b42148e3690870ce419f8e3b1d6e110475048418276)) (q (ReplayFast.packedGroup 6 0x3c1c82f81139e4a10c485340f58dde1b22066c8fb1a662502004c0cd12260cec004833d28ee242c1f6809111b602542dd89fd09e6044c48c830d067e115c07a8173122222b426481ab0a0e200c3e6873907b60d2438e890e82e7115c009833909da020422a40f58226246422b8911001204ac0978133115a23f427682f126190336004811324662462004c11312320ce419e8a79019a01c4004891510f2024446d84c301ea4b3448940cd82262464066891309ce51f408985ad123103d608984e712310336004891510f2024446d80f509864b340898919019a138c48840cd90f2024400490b3122a05cc0da88db0b66130c2f080cd2266044c41585311a5a200c89488470a7e44ec2bc87ef1232218419784ed221222b4341880081eb21e40b981b50122236c00489150b6642cca3e858f13fa48da066c87902e606d400489150e22024446d85b321660234261913310564ddc40490c506ea02f2004c11312320ce419e85a7078a21e4089891905fa24342d385cf00e202ac48581131232139c489817309c6244427a84ed115a04bc0d384c30b36024446d808d061a21841978339067628b4401880510121f3439c8761218a0f6c1ec815501720d341ca80cd01ea00fc00494df20a10bf6089897f1231068e2348f2282e70ffc1fa89150156242a089c1a3115a0214089858f28f1044e48683eb1226068c45681131082244426383d30b361c1c27986390122236c18682fd102e204440587a51092142c28286ad02e6109425542fd87d6244c0d188ad0226210448884c707a60bf448a87070c7218a42268505100a20c435982d90859044e2cd82fd122a0fac489870709e6068c45686390122236c186833b067e130c2728911121a176c52286ad122e184c3a5880710061d5c3f788110226243c69988ed112a4dac46341138e3e0244319811311da23f413387ca8e97130c31c83eb12261c1c2ed86ad121a0f4c19c833f0a0a10e421290488bb7243426183d30b360fac489870709e618e404888db061a2144424880b10221414314844d88d211aca0c890e87a70bf448a83eb122602aca3442fd8b9e0ce419e81a3115a0fac48985db09861134040833b28ee242c1e9809111b616cc383833f288227f444a93e30362156c9f0940305fa243a2edc3eb1226068c45688411222131c22683d329b6176a1e9c33b067a0fcc1e945db87d6244c0d188ad10822444263844d0c72483c16c807f26fe4c32226c09111b616cc2e78879216606d41ff85e087d7068c4568339067a13a404283c2834718e404888db061a0ce419e81a3122e2924381859b0bb6244c22682df0e96204442483eb034e21e404194a50786163c26186b287d711340d189170e0618e42cd809111b60c3452485db12261d2c371812d07d51d2e27a84f912224d64485444d8faa18e419f833d11fa2d34488812f0346245c3818a490122236c186859b09ea1b8c1f5c3eb0ede1d2c226890e8e970cec19f871d9a6623b408188948c730cf419f868112f9176e2cd81a3122e1c0c524809111b60c3419e833f09e606ac26a89fd0a12200c4058817263e25f22cdc09111b60cec19e85af0b760f8c485444d820a22521f5c09111b60cec19e808d012a21e41e9d4771215068e0d1891309aa06ac383833d067e24341e98b4d11fa04b416f83eb121e11ac28488050ec227821f5c33f067a2d3447e812d067618e4a008467112a065c07883eb231e242a1e9c90d0346244c26a81ab028e1a6c00a833906760cfc48884ef07a6243c699863911da506444a80ff020611a40788f111e160d8c1b4942487a713540d5870708d6474494485088347024446d833b067a068c48a89cb121e243426b844d12220f4c8e888790fe61f44a3b91db121511360a3890d1396243c00a833b26b21374485889501fe03c41a48f1087a704bc27a81a70122236c04685b30e0a0c3419d833d067e474420194330fe61fc452a876d0f121f4416f844d22764d4c42690668347024446d830d06720cec19e833f0156242c44a84f9012a06944f384c309ba16ac48883c5121a04bc03880f102aa1d7c3f7873923a2040c51840ab86760cf44bc409187a602ac0d1913912321d2c47e8681115a04b438e85db122a1c1445e890b0b6213e4430822d065e172448981ab09aa0fccaa79191100620143cf931f0ec220c49c086290262166c067801d11da024495247d5834a22523a5c0ab03460f4c89c871d1232176c48a88ad117a242c19f833d169a244410482e70b92020c489822b03560fcc2c792e48e3b02ac0d183d322722464456809b05b20b7c47e921f0412090437882d104ce2ea22edc3d30156068c89c8919115a176c16f91cb11f9176e0d180ab07a644e445684df122606ac8f2820112320ce419e833f0bb649643d1880511fa1d845a6891125ca4d2c2c794168bb702ac89c84df122622f4a3444df8b86176a1e9c0ab24fa1f540d188ad0e96244c0d5871d0b1e22f448580ab06720cec19f83d307da27f42d389150b624f341df855b2882137ca0143d3834622b43a589130e3a22f4485812f099206ac2c784f906720cec19f83ed13fa141c401880f0fca169c48a85b10e224f3443a90571b6a40e425383d3069220443b7890f0c5250f243ac3ed09920ceca3347e589920cf4843474ba46602aa38ec0ab24662434a3c80711226) (ReplayFast.packedGroup 6 0x1c340d585091006203c3d886e30eba024410a815704ea0afc8c988a4857f0ce419f82c1057e3d447aa842f1ea5055e36888b90eba0024114806b129a06ac242870d061224dc25c85091006203c3d886e30cf20cf419f8685129213040c2815705b20c9a0abc6d1117208a41848937097201ac4a681ab090a1c3428488050ec20cec19f8d33025a14b4313815701d6125c0b9475d91721b44035894d126e3c2445246e38e1a13cc4428309102215f4475809105b61ecc15a88d68afb16ec2d9892701562542035c229061222e43688937097204b4242833b067e1b8c2be86d90e161c3c4a880910156279c475892709ba02544a4806b128234cc47d88a5056222540d280f10ed501ae24287d500d51b8e19e833f0cf21a14a0789488afb08a418488b90da224dc25c888506760cf419f857d124e22f4055935911d6254420988c9129216cc4a389408afb08a418488b90da224dc25c88850eba25444f384dd129215f494188ea8afb13e4096830906760cfc2dd80950dc6205c3d28857128234cc47d88a5034a15f23aec4f904520c2445c86d1126e12e4442848506760cfc2d886e3102e1d743d288251112230426e894910ae250469988fb114a0ac444a9226904b13e411488b90da2221418485b1025a069c04791510fab225445244b9910a121419d833d067e130c26684d31292253495b84b926b223044f3818f0dde19e4493888912a2119c27c85b107ee1c2c4a0914b102d1b460a3830904520cec19e833f0d021c0c3ea84c314ae133c26b88c113ce24ac3ef887d12664adc25c9359031e0644377891b0da220dc23384f9102e504c49447d59096226442587df05be08a43818681025a0c240d288250faa2384429891b129e231c046887c929f121419d833d067e42fc496935908260f8c46485af22a1214e27c88608fab20940d28229090a22f4048891b056e4e3c45b84f9125a1ebc0c185c90fa9212e16f82290e061a040a3852d1172189c00a8339067e186435888530f6203fc81382f30012212c0ba4947a862215a49fc485001e12741ec493d845221f449988f10c7b1c2c2af863c926b0adc0d79528924b1c3c15b94d48fbf08a419d833f0fbd22e645c88e986720cf42738a7891cf16ec408880307da1412439c40327e91f7e315862d0fbd0b3634284f5061208a419d833d067e21f485884c510fe11d431688731022200c16683f3082621ea439c5b10b6621ec45e8872919716c42dd88e68fcb0cec19f862b0c5a1f9245cc48509421132114c485045211323c4c3cd0f11020604085ab078908a611484a091473c7c2178f04845314b411489e709ce189c114924b117202ac4928935002a0ce419e88a301fe03c43b68789110e3c141e68f02910f10bc1b18f1e8f130ce419d8f13085e3c023b6c33b067a0cfc78a8f17079a3c3a114c88700121db4114878909ba251c09784e712a619fc46584c306720cf4a52893d034a228a443c2290f1206a4273895305c21db426e89470cfe130c4a78339067a1724a5288e90b1e094c924476d84521e2426e8947025e139c4a9867f1196130c4a78339067a221c0d3876d078a163c49e800905c20974924493d8b1e24d4a96921701e2228a3b6c2290f12221c26e8947025e139c4a988cb0986253c038876d05c209746764229929e24d419c833d03b600241e083c30b5a254c4608229010a221c45c825d05c2135c7c349398e324a3a48cc565055e461248bd343291524560d8939692270fb41fc892288f3200c3e688070fce11e41a4817f07ad24468d894f0910b0cec19f862b1109242e48583f912a1243e19e833f10224c7c33f882a921b14b4295852706760cfc315862d113634cc448490b87da02ac49348fd8b764f82477c33b117a447446748ed856a4f9246dc5ff106a12143f9855f1b7d23369fb80088bff0cec19f862b0c5a17fa465c7050e06253a05cc7450171232627b84f51271231e19d833d28ed230619c833d019122de15b817490db0cf419f886c915b1c942f748a785be465a44ec33b067e23bc699891c88eb0cec19f8474912b0cec19f810502060332449c70d090a0cec19f8657268a221631680cc91075194004487986760cfc4658d33117d21d61678a6d05a121862dd8ce48e53021439447e5927234cc4794795890a04fc95d81b111151a0e1b386528b371214226422986720cf41e082290785108e12c885c83b3076421c8423200109962fe8264890b1f94234852d0a56149c2428a4f0f2a24a2242c683090a166c49f4847870640ea41ac307061a0244472482b92862d3448245e38e26094c2f147f38b6216cc49088bd11c91f9623d846d11311f461f985b12711166e2cd87d11131166e2348a4f0fa2166a3eac08f10f91f462438469149e12144514795890e226a3c4c4e911711db619680088e9724f4898887e8e3b13a444546b38b66248a341c9350922226231cc1a9025e055a2edc67f0e121ac22cdc491126914c60ca86fe8a3714e42fc82630f2a20d464845078c760a7a22bc09111c1099606a82bd04ca432c89f445582720b3a226d4ed072910b6a01836306f241fa14bc33906760cfc14b8367214a10bc857415b82b6069c8e043eba9d60ff443f43d980960e521e9c70727d90e5619c833b13a10d36465834911910bf6133829f053a1bbc28d42f18e2e52a20b9c339067e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc20988f1123622640818167116213a441d4167867e0cf40098901169a24ac33f82290e061f7c026812f034a059c1f783f111c224cc26f887c82e7033419d833d02e6246c055947712660ff443e417387de0fc4499887d093a4c620b3c30d10c10336296862702fa03340b3817306c610c400a833b01fe3c4a0b9c17d0676059c296862702e5059e066817d002a0cec19f842f088a0d8c07f8f0e819b1fd40be8229098613a40b38619085e11144a688a5110a121419d833f036222543a388070eae1f9c091844f056203320b9c33f02e5059e0be833b0a5a189c19f816702e70d8c83d416789ca13a40be81730a5a189c114843102ce0c8420182cc82cf13a4261833906760cf41e68de11e2605940b383c50b1e08544a183f30b56251210ac3cf009a129c2018215110a2534386918d057d0856026848506760cfc381953510a2212440588110c5a17fc1fa83f31e4211d400491310e9634cc47b417d82fa0aec27282bb02fa05cc114833906760cfc1aa8619129213a44a68215206a0f3449388c7015622241ff8950842b18642618433080608544a043558a5a189c19c833f20b205f415d833d0676458c1908403045213a4166c2cd0156249c44e89210376225a166c2cd12262482166c33b067a0cfc463841310fe0b3449d432186760cf419f891f09d2231c055841312862204166c3ff29d50aee3fa817d82e614b4313822906720cec19e833f02fa0aec16683210c3222ec98584cd20ae40e420183cd1282104c493432186720cfc8309059094a22cc26b930a859b14b4313801304520ce448489030c32132c83042bb8a5a189c009822906720cec19e833f169a12ec48488ff0c32458a0bec1730a5a189c114833906760cfc0be9059206a18641e68927118e02ac44483fd12a105f6296862700260ce419d833d067e05f48b182bb09de2d3447f8905118e02ac43b83ff120d0aee19c852d0c4e05f419e833b22c608a426e82a5059a100c48f88c701560aec44042cd86720cf419d9163123a231c05583ea85770ff4a7542a586760cf419f84490826227449388af28b2225a0bec1730a5a189c0098229002a0cec19e833f0c3210cc4848b4d1292100c4a08413124e03fc3c441738a5a189c0098229002a0ce419e833f02fa410c8238619085610cc48481731e062d344a48403128203fc10ac33b067e34cc47d848509d2253445282bf0362225415891b2837718b40dd417d86760cf419f817d085e0d8c833417d8a5a189c19d833d06c641a20b9c339067a0cfc822908d085e423a0b1c70d0a09055e15285ee80d71e148dc8f20802701ac009833b067e0b04274924b1a6623040ab893d1131055e009806b09d2230419d833f058234cc4ef822902ae058c0ed800882c71a0418b82dd21de058c0d981af10d5058e30c8703090a0c841aa87ab099620f43f2942680d7005407f806b116214b445c862704520ce419f888b02c622a4158846082c701ac29688b90c4e22c4242817302030cec19f8d330939004e080806b0452055c45a88b10cf2024400982bb0a56085430c852d1172189c00a8339067e058c7b08f5d086203fc76c416380d608a40ab88b51162186452b86810a5a22e431382bb090a005419c833b067e113407f849b0f2a34cc15e827502fa3f12080c157020221040b1892d1286132c2be4163820201ac41d822902ae14b445c862705760054009852b06720cf419f861909a219e458b84b9012209d410a8fcb1ec60af48168163078506ee1588d9c8203130c11481570e061a041848485097204043ef892d11e213cc30d857b0122246c47388e08203130c2728405097208a40ab87030d020c24242833b067e18642be84f30cf2024400481bb0d0a18a431687e508ce23640998101121a06c495e850905b2200c936873911ee02340df82cc8d0b19e404884e509861ab434288e30b7616cc48f80ab12891ab627986190e061a041848339067a204442486ad0b1e28fa342c67901220cec19e833f0d0a104c46586b311b91a160998679001206ec261868101561a1416c926c8d0b1c9c30c8703090a524c35881b510a2202c3d2850524020f3c9c5887a8cf31a040db878a8c370b74155938e8afb055c11486190d0214b445c8627067617fc4a184f5026615f4900861b129602ac490867907a20f3c83a46798e061a04184881110925024466461b8c321c0c46d457d8bfe1864381868106121fbc3d28849102e502435887f300120b64275894a8af7121445e88c70156238443e89332a4a16cc8c644b986760cfc6998405890a126c226415780d622e4114833b067e24dc45d81571a662504160894d216226fc4a442c189d2230449f415784520c2445c893700d622ec0ab88fb058225344ef8949080a0aec274924b11821e1c444440589ea2214242833b067a0cfc45e80ab11d625442be870b102e1fa4439841312810b0645c88fb00d622ec0ab8229110a24dc18484f30e1a12e44a48133098a0afc40187ef1022484c2558405124e22f41604405880a15ec26282bf100e20f4432832f06720cec2dd85b10b6e0f44475895101220aac44985ab0c3610bc884903c897322e403589bf11750b062be88ea857f1c34242890b0a09055e19e833f0cf21a1469c894880d714b445c862705760c241148485002a004c295812d0da224dc25c806b129a) (ReplayFast.packedGroup 6 0x336066800906720da41b78fe081a71c5448b40cd80120ce419d8fdf06f63fb2064ce7706ce3a0a048c36907023fca009c3631cf5002619d800f009e002419c94a680130334009800904ae2232009c013001221aa009c00900262234125888e8027002400984df111a09644504013862e23bc18e831b00121214296852b0a4e0cec19f888d112e227c0fd81f9054e0fb41c78891069234cc44d4009801253b403140098192004c00482b3008621c2009c485001e012c1ca8013012219aca32409180260244287800881230244007804b06720cec42192f881930244007804b0672149c19d80d30ada032446792f881a7004c38f888301224154007804b00260cec19f82a90566210c45f8e631a6602041a6819713ad0246007804b067622f4048831705520acc8b4887910e20fc41a480431d51033600480c98a1e004a055c307025e33ba040c63b0545005638385088027005414685ad0025005600a8485001e12841ec401591d2004e00980cd117602ac06480810a5a189c00a8339114a03fc07888a30ed903360668013129a08a419d833f058213a49258d33114a23044a888fb0c7a2222009c0c90026058c06984d70202059c0b180d30986279c06484d702b602ac040801304520cec19f88b3128a0b042d88d3310da05ac4794167845214b4313808101921864265909f045214b43138081019218640b1801506720cfc2749053212610c407f8f1e82c7056c06482290c321c0c06680ab09f20204296862700260cec19e833f120a20d42ff8b4d128654d483a8849121e0f44845415b819a0324009833d067e034c265882b01a6130c06484cb0d3e135c11486190e0602ac27c852d0c4e004c24289e726da04043f289450b62157c7128dbe82030cf419f8b4d13be22aa069c0c904521864069810101920204296862702b6005419c833f213e414c84984e9086203fc443415b867641d2080c0c90452186438180cd015613e40098485067a0cfc48288350bfe2d344a1867f0d62213c424883d121e509c2dd88e501220adc44f40d3819208a430c8703019a02ac27c80810a5a189c242833b067a166c08080d3106a17fc47a889f0562509c41c908b20ea0f4448740d38b360b64069913d0011034e08082e1062e08a487780c90c321c0c040852d0c4e121419c833f213e414c849871d086206bca2484e9115103362cd8503094102ae0648229019a02ac30c892702b62532055c0d3019a03242968627090a0ce405584a126da0a5c82f415b917a08a424288eb118e02ac44489510abe118a069c0cd019202040098229090a0cf419f892711fe24843818b4d09e613440b1891f100e200c402880b0cfe1f9c41e87ef106254d435882d901a622743158403089e05e48de40d38e061214185862d0ca6205ca1385d10556248c2758008819b0cec19e833f01a6104c06640d3819202042968627002608a419c852706760cf419f892711fe18645a69093207e247c2018569123a492c15240cd819202040098229002a0cf419f80cd0c3224244a088a5169a0b044a480ff297e22ea066c0c9010214b4313801506720cfc8299093086210a4451909f09d203fa064c081002608a419e833f0fbe240449b8b4d0e0624ac27a867f019a032448d88bd118e02ac470887d126609542d9855f104503260698081067e0cf400989010192149c19d815b20ca0d9c1a49089125215a46998725281623e47fa415b81a6020411489370e060cfc19e801312022d34495867f0192033427a87df10c614b4313832f06760e4c0b986170c2a05f483584a520de13a445882150b6216dc2dd83d5126614840b388e109be1ed4048887d06864e0c170801b02b50856066833f067a004c4808b4d125619fc27a82290e061f7c40b88110fa61e9c91588e1012222dc44c417d819a0cfc19e801312022d3449584f50fbe08a4242833b07a20d9c1a48811125220e4699865b11e20ac444c4173890a0cec83a83d106ce36fa069c081045224dc381833f067a004c4808b4d125619fc06684f50fbe14b431383390676034c1c9903307a220543cc834b1132458c19c833f0102412449b80131202218c1148617066e20747e140d386720cf482040c9867a020419c80c9208203240408485045224dc19f833d002624045a6892b125a131c0b188030f9a1fbc900817b07ae19fc25480d309ea1c0c3ef80cd102216dc2da8807107a218c19781730c2e18543b887dd08f210320b9c229126e1c0c3ef84850d05032649680c9116212141148081126e0cfc19e801312022d3449584c702c613d438188030cfe1f7c06688110b7623842db85b50a5a189c19d83d107aa05cc0be84a1210105f6114870310c60cbc30b86150a421ed41a1938300364f14908887c82e70ce419d903282cf185c30a919481930cfc19e801312022d3449584f5045224dc3818485010224b42638163100619fc3ef80cd102220143b087ef0a5a189c0a3911709de0322066c307061a115a064c33f067a004c4808b4d12560e4c263886304520cbc19c833b0b6e0f442dd90392106238430b8615012214846be87b521e90206009822906720cf419f804d019a1f7c4808937169a1c0c495867f02ce24b40b9891b07ea020443e84ef019105ce45e857b061a2382040c33d06720fd41f9887d010224ca0b3c0cd126e0cec19e833f02e6)) (q (ReplayFast.packedGroup 6 0x135c1ac46df8bee1b7a35dc48f0e1a4f3c873875a827f1a0416f813e812716ac8ee4039812600e22a7c0930a9d0a36049828c8aff024c2bf460981261aea08bc093022d165e049859680d3024c0344607812654ea280c0932a3d13fe049953689fb024caa644fb81264dea262c0930c11125e049917288ef024c86e435d81261bfa0d0c09303410d66381940686a706a416d86072331067e525846b148d050e0a1819f167e11dc59e419f8906535a0a1ca13142a11ac50b40c7812600e41ae4093818e4cd404980c7028613ec27f850122ca0d8c1bb84991ba9024e65f8df3018e0d943a684fd0125066e017920c832b0b848f040c7868a031a0c6c3ff166d031e0ca8353018e0efc0c683591b5106362d580c78df61bac2f78da90a02031c27d94a5139d031e24b819506a60ecc6d486fb033e1bac27d818d0a02031a0a1c19b08d213ec27f84990285125e0ca83b506a5066e26281438286066c04941438286125a262c75d098a024c1c18cac898b050c2628ca48ebb0e241b9838501261d360a18dcc8e97191c8d24739860213ba379c59f0bdd1b1e87a87b50196033c2fc93370a7243d469b87b90562468a24bc4971ba918ce2a6856c898b0dcc26244fd87060dc41c492e6833737cc1c3836d033632d224bc497196a13161b58cac892f0dcc1b78df2880f31bc2468a74850f187c28f90d6842b157c2b18a98832b13140ca821509f613fc31284968337377c6ea419589fa13ec14386330dd6063488f94e50de6067c0cd84fb09fe06340ca84070d8e11bc15b8d78880f0a1c31984fb09fa101a379c4c50c4a0852363c2870c6627fa210c73918410a1e1a284210de6085437584c30d8e1b3426290d3068a36bc220828719f91b1e2d68214898b1bac37984c3042a1d2c36342158c6608543a69244842b13ec27e82150eba13142658aee8ebb13f427d821515d61344572474b8c6613ec27e875d0e961db43b587710eee085426985a718e11dde27d84fd07da2b923b8c4c50996133457785a715d91dae3b584cd09f613f42808acd09a630ca3b6c75d0e9613ec27e85010eda133426983ef18651db63ae874b0c660fbc3b5c4fb09fa140456784c515991d2e3b58def21f63814221874a8ed710ac702475d8c661d342d692448e9b18cc27d84fd0e9a37ec56b474d89f613f426a84cf189d1d2e684843f068a33da319c2ff098606340ca8026817306b405c45fd8c664acc19584510bfa1ddc3a646718e6619c23a3ca3b13f20b744fd47418b6e194a195c63327e90afe15f925505421b94195473d8b5a53fa39cc3f507ee315a399c6210a5d1c7638c85a90c2a17ba371c5f90a6a1a9c2bc861f105e436406583508dbf0344218840c8daf14e421f86a50e662032368d0d50736434488246b38d164eca05dc1b5017500e601c93668d5b051434b82e7286d1a7e05d86d724ea1d12344c0a5002d1a16108852e8d070ffc0da91b68cdb0fdc9de465b8a9a152c01e8016871b2a7c5568abd071a2b022a9c67f098e204440180148173023c0828043055602e22a7c54f0aa500260048740875300241d4465380124ae231ec009292d075e00481d6896f002425b46378012546209bc009026d18d600494f88c5f002431a4629801254ca30ec0092459186e00495488c2f0024a5b46158012460a305c00926b517fe004936e8bc700249534099801202622e8c00925e516de004914e8b6b00248d0459b8012461a2bec009146d15ee00491228ab3002486045318012430a00bc009002d14be004852e8a5b17646e4406fa6fe01ba295c6a50a39072e06785f90395149e0d791d2867f0cfc1e24517832614c2035c70900d50f0e0d583c287a706ac1e943958e1a0e52166c2e1059914262d985e28a0b18b448c42ef85de497a258c1b109610b161708516836f06c41624127836e049a26fc08f24090406239810089771c54a4544198c16106225cc68b2809009629c8024873306dc1cc4269836654a2086c10d04d1116e24a845a89531c5494944a785d6462a026c04d19f112160268d4888f301346d34475809a32aa230c04d1bf9115e0268df6889f013468b444d809a3582224c04d1ae510ce0268d2a884f013466c4413809a3802202c04d1bc90fae0268dec87b7013470143d9809a372a1ebc04d1be10f56004919c87a30ab49f943cf85be52821e6c1ab23210f0e383923e872b0ac49fd4393834a442a1c7c47311f902fe1fd80be84e318fc1384355834a26ca1a6c5a7279504d609a947e80f31c3c03c434ba38e44b219fc3c909ca0eaa19ec041016d033638880cc86771c6c9314339809a363a19bc6e702210cae0c3832a865f09040c492d6864313548f1431d836e0fcc2f0431b87f6478a169c08525190b3626785da858306949c084d50f4250b4405811d00290afe37786e705c650fc16942bb8012527a155c3490f9a1f8c1ed86df2729070e00481c2854b15348bb429788a64a82146c6610cce1bfa0d1c6370ab1044e78384270346044a114c9d1051a08a41bb83651d510a361148e9d06d63a7a114c373070a0dfc8194215899a135c2698c7482fb14eca8e4173967e2a4459493e5168905ae31781678c3a1cf44c6416382320474733415b8cda1a22066c1b507fe4982009c2551cb9003e1ba8fde80130334007804f00120ce419d8e75002639da080c5bb0f9d) (ReplayFast.packedGroup 6 0x14403794ef0132526a303c541116e093c12c8607153d22de1dc872b0496135c5ca4863a596178a037c4a100dd1e2e2b1855f16651caea5e824b154d181e2a0824f09ae2dda1e7d4bd049e2a7a1dcca4d158e30645e381a501e2135c1e743afa69e1282037c0b90ae202e402888b71b6622e441f83af077209e410d85ad0b4a1cac431806f2882181c3c548b980a251049ee90fd0546190c00448b780a202e445b883f1b6616b42d292df29de013c04c802d21fe4d3ca47872b0c0f1bdc30348b78b4a20ac87e8f26916b077c29748af856a274a44dd27b11362872440cdb306d502e60178050812f0fc405c406f812e01ba055c1a901551f0e38187c28bbf096c2ef46eb87f61baa25ec713115d0a9625e82a48d231a4444048b3835644320a0c09f028102ae27a80aa8f870ac43e145df87fa177a18ec5b106391a7629b869c9163122449248af8ac6541a456c2df2559222ea5d94b090af0ae44e245858dba184442b852e8a5314a4594898d04a22bf2017c5ab068a020c017931b0e4a4394456934f012e529426e858490db1564150419b911621b2017c083005d024e15b8a8e805f16ac0499441018a15242f682a3033600bc8f2820b0ba122ae5a18b29056e284a445c88b05660ae4609486d965e2d5415b8a168f9f506c297478b88d251522d4c3010f15055e11187ce8127024c2d481568127020c04944bd81ee07cc0f68c92854b03dc69e81ef192d024e03180930942024c96d883f012648941a2886c8127024c2d59225054a466c25e442d885a284a454cd6b24ee4412338c5670e3e18bc33844bd8e3e08ac9bf85ef0b3612f496f904a91473cfc0f68f8281274b6c4518093107d229615982a7145d228e912834501261284436c56f0a96510443693c8812716ac1a28277050a0bfc38f85ef0bfe1b7404948a19fb23db40fe8e72871f390c795438d9e823cb40fa8f8882032efc080838d05be1c1c0d58b65071e2f0a44fc8a31141181e237948f0df2181a44ec89f1139225e44b8a508c83190450e46358e9a18d2451c24b05c20b6c5b548a184962a7416e8aa8913f2bcc17082db1649227654d94ad151d09b613682ce910309bc168463596ae285c59f8b2f28962a52298c635110100f629884530079226e50793e513e92256135859a8c0b18141ae43a98e3e0ea21e1c2df0785224e2e1855090ff2254449887e8a2f04ec28b485b81fa005a28bc1930a2e04e442d48999d2640ac1c3901c8eef53bc07f45bf8b7a16fc3bb441da5ee2a42089c41d0225225e59a82ad175504065fa8bab180e04045bb484796ee2a7c5b8943514411d3650b8b2f05522c4a216cb2905522c3a1b6c4d309a22a6a1b5c74d06d610b481b836d20b90daea73836b108d181e30395430a5d22567cf8f9106ca3ea2449c37706d63e3a448d4b3111f223c1c3837b1fd1223e73a83791d05223615c82b3159121b6237886d0add222ea6e8a4a91131c7c1d4930f0bd619bc443c5bd0e6522167c48e5f07023dfa441c747140d220638c86c890ff3e847ca41578e32055a43ec2b90562261243dc82b0541204e081881325dd21e66b8837b192d21de021897090e7137490c4871878a0f2426e806c887b1bdc21e486d8a96550a435c86b1cea0ddc73d486b86fe0e147f048659fca3fe41bd8e7e8b1b1bbc2c648639ff2400c1b68fee90c328ac5238a210202290a2c6c58d1055216e2bf869890af0f141e483a709dd214e87c92a090a307e40f68e4c909f20ac1ae4497862a090c1228033092d07a601981e89097125401c835a9093010c4c9484388a651c241dc83b12ad21062e183150e3e18bc1ae483b85522612320c2a91631125e24b81e88c0b1814320852e833f067c2418471180520e60d8895e906f27241f989d8906b0f14272806c905f12bc03646dd8dba0f12415c6430c7e14ba412d4230961208e42d879a8f0b1e144118e8b06c63a22411c36f06f6403a3e7c57b0f151f363e7811f0f9920761bb8e92902b39cc7e683691f9d1fd67e88e7306f63f323f9cc9b070236623f4c62f0cdd1f9e1938329031249aa1e9c12d07a51f7e3ef8ed48fcb52ac3c547df816602bc74747dd8322062431481688fab1c6430b85ea8f9f38d408e8e928f9b046477d47b39ce63bb47ea429b839a03dc262829b0afe14ba3cac319141d1e2e31287170d911e260f481370ab206823c3c6ef0dca19ba3c2d0191d1e0da480847818d7a13fa3bbc73327d11dc63178d8c8e6b036c00b46f38d4a1aac7c645698b3617ba2a4c6e70dee17ba2a3c081054615242b442bf8ee20afa295c5d90a5515162b785470bdd101e2de86f2836f06dc23d847314062a0c1708a4a836f15140db82e1080d06de5238b2b16de30140db8c028a8b2a4c5008ae1154606dc571433384a22bfa0e3d06d203a3d14199828504460a0c112821704ee071c2a2909b1dae3c6484c8f5f1f8e016400e85350af2033c2fc87348ee34ebc8e6824b04b20fb45be40fb81a2053400e80fb00e91db61f78ace8b1316241d541538af2054a1abc01d06ae35aa3b5c13d002d1d76a3683f107f62cda3adc67723111d3683894028dff518c92c44bb87f212ea069c48d07f6034a37dd39b222a548a375c70d036a01143c042bf857e0fe41f7899119f62cda15fcb5313260fb467d8b388427099c17182be8283084c0a0925086b3))) (q (q (ReplayFast.packedGroup 6 0x4bfc24f829e80e7150c039482f9d9a0e047144759931226443ac89968f77395c0f78f288f2b11bc25088648f173dbc72e837b1ee5003e7f4800f1ce91dde00f8ca08ee315e465046ff9306264437f898a8edb20fc2cf86088eab2a641588a8a8e8f131427f828a8e5720d41e44671834e25a22d0c1b503562552237c4690e5611bc3a384690b4219c23a3c5a10ee111be237886a8e5711a414fc29f0bd911be23792ff0f2220fa363c98923c226422f9c76d141d10f63638956853f0a7c2f9872508790cce1998b2a8dbb010c36345f3853e50e42f941d983b23ffa341c8ab29ea0e7415c8bfc8cdf19bc15988568cdf257c15a896c8cc7170c43146378c6e07b40fc8e468c6f39840f98f2e853f0a7c38f843c853f550401787910cde066c41f92e9231220ac3318637053e190413e83fb0d051b1e5078251141119be2ad92e91eee39fc80291891e7207bc33746ab9666094458246839f524074a3987948cc72144331466f9eee1e44017871d1ff202d44c8899512ae26244cb93e50e0e4fbc4b882ff1faa1aac3539312807700ec30e466b9d0a3cf40f78f7a8c0f3dbc73a81ef1e6d107e3a3888314a20b6c520411b9cf6046c778404f912e013c20f443d8bde159c443843c82c7452430381628ccb0e2474e45b98b7222ca331cf771cce07cc79841639eee058c770465d89f614ba1c3d475070e3af41bc8ea2870f0e1c1bd905c8c83255c4ca82b71311073e2a681ce80cf019c2c4463784ee1826415829e8c0f047c08e8e308b4b04448b0458d83220922263c1af28f505ee26393030d06200c0bd87ef237915065aa83ff1329145e44e86d30a82158428b4547a8f60c949dc8c7c8a2f145c5e482df1835038e071876b059d12d61e483c5096a162228cc519117e1eec5ff4541913a1b4c2b08aba8a3322fc17082db17b1106e20d851913de0fdc61f451987e60ffc4ea451795762b22259c3bb0a31008e011805088d7088c10c8690886b1bdc2c640238106008a20dc9f318fe0fd462143ed855a2ef2089c721096502e608980b8879f085c3f3435d8e2e19ba15fc4dd1b0d0aa63aa8a18854f2b644bd83ff15ad09d65a083f9167d071e94a8a5b07da29fa0e1c4af083506e6189863b0afd050e58d825315f1044e2b2878b182d02e63c58b3081330c4c427404f85660a9c51c404982260f3c12c94bc804722ec1a28db325be01440e38023009202e40a1835d1b6653bc96f8051038e008c02480b9009e43f404c802d04ea4d3c1d7808103860f241e2906307220aa437b81b8855347340548cfb057e3d1ca5e93bb083e0aa442386ff15f5107e320889686bb0d1496f8051038e008c02480b9009e00c430381438cd6050c331945306b9105e6758d3b07571114363435d993a0f241e28cfb06ba12d41d543c3841a22d21d7c3010fc90d2631d85d085eb068411e808084eb18dca0688b6838f53bc028802301320eba0b9d387086a105a011c3450045050e291856c8047008c05c94531101008e45d80490172014496f94ef0152510417a8db319f622042b8877b2a42070c02790fd0c6e008c2a391cd057e05cc1e281c71e8a3fe413a82d903da050ca5e42f5809e00c443f4275850609f4036822a8373126436e8466836f096c235419f8a823bd20b9c473091a21845388259142901b60368d1282873c6476b814d2039044e3958ac6820318b40818c1480db171403640fb878a20bc1e4406f90e60f22024c345017203ec028821b00de143c2d690fd009253bc04c934f0b4a18bc027802d010208946d992df033e15b4a29852502260a2413f86690cca19740dc80a926fe33ec15f82cf0201044e05c806f01f6014410d850f033e15b429285a50c5e43f4027802d010201242d694ef01324d3c1128db303861ddc14582751bea107c23384990286044c21681728203040444e8fd11e7e40647ac8847045e0d2457f41018202228c7e84101a39a227c0db8100833f169428790fd0436012405c805129de02649a791cd009e00b404085ad044a36cc2c7803f0c12184c310827f0e66068c378865f0c160b4423481c320fa067ca5e8ef5113a0f0c17a85168c1301449a785a50c5e00b40408db30ce64fa40d1852f0d2212649db82310c120a2a154c25315ee0aa4504484794222c341548b268fa30b7458f476d941a0b7450e4517a97a47340b984a9113503ee037804f006203ec1a285171f4503ee1a2805101f618260e1877681f743f4037804f005a020410d82250a1e014405494ef01720a2c303856d0a4a09d46fa94891dbe03ec216c42d114a2e84156839c81f73b1476d8f6d01f63dd2303c04f00623e8a28bc66910fd06e60dc816f02d2064c304851687732ca45a282e115210e36568876d15d90bd626982f5160e094c44b419fa39a12a483e83b90c0e0e340fd8319033e1b4a1dcd1cd095205cc1dc86d3113e093c1e7927b14410ee60b991cd0952181c9c78847049e0ee2235c2591381067e3e88bbe82e715040b94143a39a050c2a0846b0906067c1258a24917f2ad456e82dd157d22f60c5816880df01bc45dd2f100a1085610a8af10aca2a5a102c66d040922e612a8af68d6b1ad4127825b13511ad64f9824d17290f0e54b8b5b16a60f0c590466d8cda093c12d89a68cdb2e4c12689f0840b08145ac418da77e1ad49df866d031922de2db824680df) (ReplayFast.packedGroup 6 0x142208bc1c5022d087e151841c843b05f410f817d1086471ca6990ad1662264c18c8e2f043a2262421c84302fa087ea6981611d560ef42a18e2f043e262418c8898908705f4a698eab215a150c598899316720c6471783f1043a4072276ce7f1fde0dd4801416f89da05ba1b2c37f06ca3ab2370c6e70dc120ee1de94c690731aa43798fbc906f3edc3538fb88feb1fd476e48358dd21bc4364460d8c1a54022a7c2890c5e4c221afc54f06bd0ebe2d683ae882f34f420b8d588a373a4428d8e88905f3efc73883691f8120aea66951088bf117c87c48259fa63f742178fcc87e70fcc73546918d2a1a4240bc6ed25351fd677283811c61160e2af85828d231a44297479587321e523e7c3990f9e06b44e0466f8cde4fbc50b4671834a19c23efcf871f723edc7b486e31e991f465908af904aa261a3e7c3990f2a292a3ddc5a1250d0fce72a8e5f1cda1b8c72d418f87e64eb41ff818e8f2b06d441c4429887e10a47d94791932213444cb436da5da27ea151c36d05462d5a3b5c24d16e907860f085d088fb1c0c23e420f859e083c3b5478b84a22bda221c4431f191db67d7842f1f7117f69758ba4800b07c4002410b821617f22a9c4f50aa51d56246882488fb11f48fb4421a67a108441b43e387c63dfa357c3290d5e0c9a39fc329064e1ba498a472ba502081238ec75513e910861ff84208df3035c233465196aa2c4c1588a16823f047408f8e3881cf039c76f45a183621682088c5250c7e04421eac3d50b6e0912132cf751eda3d247b882651ec9101e37384068c97425c328864a8dbb15aca89857c8da7282458282b715f51af630c86308ca3193c32890a08d133a1c73a842f1cf919be9f785a08cd70b6c56c465b84ba510a071c69101c6078429740a5a1b61dcc05243e781420f9a07cc0f90e7e2d6a221cf6b1f663d3c1328fa4887b110c21e465781420fa2120c20b04810fce1f989c28c2f20bc76440038c2e000a320c6b5160e2d6c12a89968c2f074c1bf8c9286b71c848d540a7aa36028c053835a84e715f41398240816725ac1278958816302cc05843f387e62702280c6b70d7a14021b6c36d083909061ea82408be3096c2f8460796ba2d5426a8a988beb22e458a45f1954e093454b45bf8e1a195a2cfc25b049a2e422c2c1bd09d2456a2b3c4e902dd0f967c98f9d08563e5a15dc2bb05dd092e5ab8b3516ba1bec50e415f82be556a0a1c07b002d012602482db02863de41258b68828709640a143e3885e3e12052c3e507c602940f345458da6227407c825b12e9150e8e395450afa3b9c120443d887e3bda1c4ceff0882405a06dc2430afa090437b86f107aa036ca4c438787aa09120b0c38702c210f41be83891d3d10f60b0904f06fe3aca1f9c3f307fe26ea1c2c3fb07f2264a0c7c3f717dd0246167818f01210e0e2d988168143028434441a1887a25c20b0c38506ee0e0c753415f82c2057c0d0452195622ef416f8b9a898b26f44ee82e112f5107620e8b3e893f2d5c3e88b2e82db05b477e446b8ac2446a21ec99705be261a203c6ef0dee1be43024331856a2812151c4d715290a7e7b68e73015e3b3a118c2310d2e5222063c021003638d201cc0390342031c050801681671f7c05980b51c59072638c86170bdd02c67638f830162397a04bc54303f207b47224091841e0b3c0c8865a80df134c56d406180c201bc04885bf0be102460e4809100c2127c41f876d112a025a064d0f71da102460378890801f003c04880c8839301bc2f64097907e0c4c39285a70b3e1db404c882b098a099c34c82a309ba5132037c5ab00c20cc414f849500de018439290e506620a7c24a85ef28e219dc0e4856708d2127c0178071080e529c2c2843d0dfe211c04b833283930184198829f092a01bc030849f0662159c14f83a10e4a17bc2cd85f521ca1254a389393043211ac111878b03921fd21a7c66f0c8101be39285ef0b7a43941e283c910e201bc115801103860a1413b85fe86630184392854483934384030802f0b9e492c44e841f0c0e19ac44f87bb066214dc8818bbf292a07242bc8819049a01042908b6f069e39da203c4070a921f3a24fc32d00c3127c03085bf29e5186e02181b5236a12c22b4d00b201a1aa480441b9932e262416e898680c3127c030871f0a0e09ac30d81b90ad1018603081d3054a0c54187802f10f21d3437f83fb1a8e1b7465446ff9076262231bcf8d1f1616be3528f868a873cb40f98e5e88df2274036c047083d01862d58791093e1c7c237802f053e17bc87286770cd216bc2cd80610e3a150c1e2804f072201b417f82770bfe210c2c2875d108e1d3438392c50dfe25c22c2d4a70c6e07e40f68e4b06c63922036c22b1a2609bc0364543893e1c7414f866929f615242b3854305fe09dc2c283c88a87127c38f85ef21ca19dc38e829f04561cac24f802f0b3619a42a1826f0bfe33241454061893e00bc38f85ef0b3616f414f867721ca53ec2a487910ace11bc38e822308d634640428060845f010c507406180e219a40e28543009e01843ca889d0eba1d343c28e59204a408c79f80c70d4a08bc095934715111e560fc81ed1ca239143538e5280c3529c9d1936928d651c4030803d0c2210b47ab8ede8a871e2c3fa889d156e107c44f80470a8652523c8c50f093d150e1fd8e7a893f16ac3ca8791107e)) (q (ReplayFast.packedGroup 6 0x2a62059c69501c60bf2048c271064e148c0c3887a801b09f4011828902a60864113822300e2003417c913d0a1e4b5443a86af064e0ca40c286e50dd2024405980b501b2036c15c82af13ee28d44ad8a33027e287a06dc0db145225b45428a05150204fe26a92cc81b70ab44d88521234d036638e865109aa036c06c8b59132a4b3458240db94122864966895681b30ac443e8af7259a2c5205ac0b5143a2c641588b5c816b02d41f68a86816b0ae41578a3881673db47be8f7b0b2a1a9c5208be5164a26e45ce8be327e22f9a048c0710c8202440a883b5282a4f02048c205012202d415c80b3055e096c51a40b58e3a0b7c3e84091840a008c048864f016a17940e78096816b1c743e883d30b0102461028e9b03f21c743e882a90b02036c09f400d84fa008c14481530432089c1118085001a005c06b817d02b61de48e3819d0a8a03e4027809101b23a6a048c15b0122055c74a81f90dfe02d480f41578d4a3a6406cc1f900861bfa048c0eb09860eeca0a882f1416056c7fe80910dfe4eec423825d0e0a13e42d8808f16162c6c547830b05220a4c3409151058622b2048c1f9055a146a027c15107762052006c08504fa0a240a98219044e088c00694fd07760ed4a0a84430122013c7b64091844e0a24111821902a609f4042800d29fa0eec011883f0fca055c2a594a6809f3d247bd8f651ede3dd421786e2801b008c006804f1eda397407f80d904da11ba006c02300e20994107869105a200340488787107e46bc11f426585e20eec1da9415088609ac216826484d709ac35383e285e30bc466483e50762110c13586a70b5d0bc601183f30fbe1bcc2378f8a853f17d44c2427186521abc13e833684d73ec4217842b1f360eec7db423f9cbe3db47c48f8d03fe19345ac8b33132a40bc38992210a262c148e38b3a833b083c051878082a7021413e8219044e0a24011819d0e3e22241d481530762018433b87cb03c9054e38f802319920d142ff8061039e054c03287ca833b089c0ce91890bd9087641f800e833b008c0b2c34500c1054e21a886c819b01c4144821d033a074c0a48283019a020c1da8219062a0c3c113817d1a7e356469d8d1d1aaa351429c82bd0d4e054a066c0cd0dda0f82066c0cd02ca08fca0a86f503260ed42608738847f0334a0a816505121bd43768193076a0efc36493c0819b01c40ce814903a608741448315061e0864141808302fa1bb437a86cb06220c546ac8d3b1aa2347469f843f0d520af43718be313722f940668b6a83d7008c152419d83d606740c591f483d708fc10e8315061e05f414483b11ab20d0437a86fd033a1bb441d83bb03d6351c8678d510d4a106a11fc6ed031612ca10ec6fd0dda17a20ecc0f706220c4c1878d3b1a7e0a3ca6c8b0a82a315a47ee8fd70d4a3f6a02ec1510882008402e4007800e140208bc085067d044629c861e81b70ae42348b4b091e104432840c984d6044201ec1b713d5005e10e811702fa0a2406d82090416086406b821b04fa075c304815b00460a0c075816b047e03f431486530e82005c37b86f10c2200f41c781d92a2500f6138817d256a063424f848309522454064803d162109c60be92b51ce60a7c79a81ef0f220634363423f82d6008c2a28cc91ce63f7414f8f351fa607bc2128758843b05f414480db0412086406b827d03ae18240118283107e07642a2809701621bfa0ecc17d051203f432985cb0ada4fa208bc17d0512036c104827d03ae182406b80230506045c0ec883f0e421fa424a8345014e514c32980fd0a8a1e120ecc11702fa0a2406d82090416086406b802304fa0a0c0b581d90ca603f406e8545068a20920ecc6f70de216dc11f861101ba332400b928d007a3b0208bc17d0512036c10c80d7043609f40eb860902b6008c141854f0c6220fc064848902d503268028f3901923f548038e7f0d4e07bc4cb40d785060a240b7864b04361b3c2738289050605bc325821b01ea05f413e8843022e194c06b8cc9041a556c10582710a5e08742a584670c12076424c82f083b305ac41f849b068a076210ec17d02de192c1068289050609f410d86cf02d6045c304815b00461f94318883f09120e3c27384a10439045e325828902fa0a0ca30955b004633242d680f50ba21b3c07f80d901ae05ac0ad83150ef254e411e84670fca11dc08b8631107e144424484ec8c970a240be828304fa210ca30955b199216b407a85d10d9e03fc06b91c701b6073c3bc87e508ce139c318849b139e192a138c68704e21b84364821b092d210e2db8cc928ad1e0690e88448bcb22840fd81f91d2d14c631285308b0704140d284cd0b0603c42f2421d843a3dda3bec571231201823b6c20b04e20f0a35bc68105be1df227fc66909fe189a32ec05b21be49dc932439987320c9207ac6e701e90c0e0c988bc82df0c0c042950d051205ba27fc6bf0d7213fc32e40b7836602da2cec02f231210a6028806087cb0f94214876c881f4c9c93b8bc0800f1c6435b859d0bce1e0432e40018bee001c000842f081e0d0a25dc48d097520b612e83fd0839160e09791ce84d309742c18268846f073411b474984be50723a2c10508f64b22284c10508f6533a20ec1ad0086124438782b72a621d22155c08f22220aac3a240c580460312151c48f0362244409142078af2081a0e2c253105a) (ReplayFast.packedGroup 6 0x2db45c2924b26b202cc5508b81058a133c02d41c192722e12056c0ad01830cb45b640ad8136267c5c3882d144502762ad80d0813709cc1308317005e067c04d8a2305662e1426380ad170607043d68827097a2de404e91f4815b098418b802f04e6067c04d8a2305662e1413184c68137098457e809b015a526c59f40ad8136008c9c282871522284c0178b41062e140c04180c104ea123491a938d168610b41ef825f04ce2c7416082c7015a2d12143ca91062e0ee416d82bb163909de0d781050a1211ec3a987570fc61eac22886d50649098e3d7880b09750986131826125fa2db4139c02301064462131d2f10c8e0e740178b6d17f6157c248802f0d0615c42e484a1200502b610080ac84c32ff489c8b868483139c11ac5ad29f9024609682c88007000c04841578006055a003c003000d08ce001884a8453000c27f420f80060d7a0afc00302bd00e6001803883ff000c3a341f580061e220f9c003051907c6001859683db000c27d41eb83d6121c23d8c4883d729bc2368a6483c309741ff94ae83b3314462f8bfb058a2b620e9c25f0c265072098c4d5035649648938130839706b491d41a9870a26441fe8b52823f047ca3941a58d1a16a20cec55503c106560b094c90451064e0d293d48317097c9d8416985da01da0a4c6230a5d04660088240821f5514319936282130b9c92b40f789aa065203ec48f1166201c41e85b31016200c26a84f30e160ac43ce862d0206208c9e7931f219a01f4151853f0aba19f40e540d1804603dc06881091c9e07b41c7410981a207ec1c740f781a207e41c740d181a20e3c0ff81f31e6503467208e6903ea0e3a066c0cd068a3bda002d0d90eea0012066c20f004638d2055c20904e5016e92e87a910621ebc3d287670f4e1c240d4830709ea376c33f86392406527416690d5003a0cd402d91050bee034445488190f7e1f5c1cd840d011e02ac225810910221cb42dd88de816700bc294407f899e19fc09781a90f5e1d9c3d2863902b2480425580d106ad01f6186838280ef08240ce40738ed21f82036c64d00d901260598ffd06d9000e1a2804903a6000c1bc8d468093012403e80030ab61bf43768315061e089c2f5817c809301f403881490006156c0e9802f044601fc11380230fe603dc0f8831106260c5418780491ef22c2c2ea829880bb18b42df400380e601740018077043201f664e807d01ee0734214407d993a0bc203bcd2300ee3274115830b04fa08d203bc0710292020c185400380ba01cc6a98d1d062a0c446898d451a7e074c07b8003019a332c00f805b00fa051c03b873b0e86032c3df881f04fa086c69d8d3d1aaa0a3c2bb955321ae098c2518d5922fa352a03ec0031a7a008c152827d03b1000e03e80231a7a33ac64981191a7e1bd418886ed061e107c2d688170d92139c087800280fb0214181405d80e60c440c58193061e0174119807d1a7e355411381690b5a07ac44e407d80fa08cc02e8073046a335c6c242358622062c0c98315061e089c0b48c9d0b5616b429d889c80fb0174039818b062a366c1138c9d0b5601f2119c07300ba08cc06682010456033418a830f193a16ac0be423384fa033407b831106260c541878d3f1a76355464e82bd0b5634f41478b5f13562e5c5cc82350366177c584405d840201cc2c7805d019a08aa02ec07304ee33ac69f8d3d00ba34ec119814904fe352c4198d5880bb08042c78d3f03a614dc07b82bd051e033c130805d04561e3c6a890c9076a0a1c6a242778b1e080413b80830b1e1bf43768315061e17bc0be4277845601ce0e980f705060b0c1118c9d044a085c17885cf04ee0c2c168828505ea14dc03942d1993a33341688cce8617347c1688d2085eb341c6c28e27075635a2178c315061e05f2168c0f706260c5418781ed051e2c2c3c5898485870a0c13b81d3050a105a14cc0f719d235a2149c54d0b490036041800c852308041154287857a017c10341f783ee0a1c12789a3072a2662143c9af072a27aa0fbc59f049a096c0fb4271936a2f545eb846316cd09b612b865a84d706a466842658d4e14d4143423f8d4e14d42bc8bc11032436406585f906a1083e1bd8ef883ef2c0c5b1817ba736201c41e848f0e1a1e6c31681f725b9055e297857b0afe1b320a9c16b0d7a03e2000c539000100562688014827b04f413641518f9e140c3ca4145835619c2085c10b053104fe8898546821b0ffc0bd4049862e0122071c31505e9036e383855281b30ac440940d7828a1a5ca4640b589ce542a00ac1b109060052059c1a5034e06a44af40638046018a048c57b0c0901f6193817c80db008c71f83451e1a0dec78f404f832e0a840f440178c6e20e441b400d82a6086411382230512008c13e800d01220214059806d00fa005c06b854501b20c14027407d80da088c10c827d001a02cc042809100463db472e807d08dd01b6111821904fa003405980850122008c1448153044e02d406c80db00fa107c44e806d0566396c72a82bd179501f61118227051209f400680f500fa21b206dc085004601c427880ff2ab604341a4856b047d036606b80f8816b09f40068085016a18eca30886c816b1a6c111821904fa003405980850122008c0a98173016a03642a2889d0a2e01b473440d982a609f400680b50446089c30640b58ad6105430440938126)))) (q (q (q (ReplayFast.packedGroup 6 0x6600c913283ff06cc0d68a4c83eb273c00d41f190a6141a0f6c47f03d5079e26b88ac83cb261c58d825d1641077e29181df0c11073e5898b190f462c220e5d4b9041216320e1c4690d1d037e38480df0bb5070638193d90d61057e3b9855107d1006e1a280230036222a01ad16f0a4a4e8c992803502bd067e011811e80370d1400d802303823eaca53829700c2532200dc19f1f5a008c1a28fa71f2210bc0e08fab1cca17dca5385390036152c3a5856e833f008c73281c31f560e040cf41c380460d1400394a68383156c0118f98833f0d147c8414f8cd2053c2b8411f868a3e6208dd473023e046a073c0e7051506660ee876c807f00fc0118e7e832b0a2401b403f807e0d1443241838366023c34f82d6823b008c0b2945300460d1408e850f00c605f495a81190486065410d8219096a07c208ec0230ada152c1a294a6822f16ac2b84065823a43b42e186c10dce1c9c0c18065022e3fe401191c51fde0dbc73f4183823a008c87687270d8200bc717834f1cfe3fe48e29480823b43b439286c125d1045e41f92cb0ba1032e09680cb0f420b2a027c2e1064100de7788037068a3bba01bc02306f638ca014d225068a16740cc8023068a01842a68037022e060c0ee804f041600a2027c71f09fa18ec2a68245023a013a0c1c63b03060a4a08bc023068a01842e185c10b7a179c0f3800b022d0666011834500c2061c01b83df112a060e38f854d09fa047614d94fa806f1c7c01b8023068a01842a681e51126073c10682ff03fe14ba01bc023068a01848c48023068a01842a6871f01fa16d40c181e5112654e401b81cf2a7e057c042820d108212dc10d811d078d060e011834500c218ec07e866304fa0a4a0c0c5fd0e99041608281ad00860fc4155403b801600ea025c2e704de0a2a016c1dd069100ae025802b005a057a0bbc51f0dad053e1a286690b390476872858881f71aac12b876a81c3431ca924005800a4c7a06ec0052549032e0028182818b00143b74053800a2152026c005102100c639a886c805b00b40254029847a07d2012c43d0711001613983d7000a00a401280078a960e82002c181000a0e04230400588c211d400290fd089d00160038227000e121410c8433082614cc00285d507b900a61ec8345005211e2003c007009a0a24012402986d20982003c4270302007c27a84f3000e104c0148457088208844064029830200a4230803106fa0f5a018c0070052118401883d9004a03141f581810c060d042298d1b078900c61b381808053009406283eb084e060400384130a6e180c00f802908760f5c33487930d361ae435f86c503da0ce4297814d081e1974219858b080900a601280c507d6109c0c08007082614dc30184f909ea072c20281991a36038489583a30c16101c29782290a961192003c025018a0fac3018181084e13dc279803108c2001c1d99267080a191c3348de307ae11243e4843b0449001e0188461004a03141f5842708ae053c01480070f2500c606283eb0302109c27a84f30a6600c422b8441029e014c9c1403183020094361879306fa0d9c1c083d707b211d4333803108a6106410740c5884e0604218840b0fb21f6c3e387fd0f72450c20984f509e6378c20283b31b8e115a014c02509ea13dc27986470cd20f5c2248437023a136c24987eb0ff5009601283db084e00a406280cb07d6037423c8445282a013206ec025084e0eec01440cb885e032a062c029004a109c06280cb877611e2062c029004a109c0cf841307b6008c23a801b0a6a0d0c3da87bf072e0ed4202402987b6067c209853508ae00a406284792ab21ffc3dc834300360982062c025084e115c014819f08260f6c1d887f9080900a61ed843f030100960cf83db082600a422b86a5004a0602014c3db033e104c062818102ee0fac13983d70a6a01c427a84f7068243d422281c10f6a1ee425782030e5e032c4108c47089a114c99b932307b200a453140c587b6067c209817707d609cc1eb853500e213e427a804d01ba0a0c19c86a71a5a10141d684af0406070c2268453047e10cc07d865725a6170441a8b8f090a031463c825513d109ce1a2847906fe0986011847482ef05dc0c0c34508f105de00f955680530ac4248817703021b6401488d525de0dd4963402989f213dc0144225823a1fb424942218f72053c68141c1884e101423c8539088a072a012c4f509e6009421f94e2833f0d140e0819f084e11e41ed85390396101400f853909ea13cc1a183b30f72115c3ff822509b21aa419c41cb9bc61f149c141c187b611e421f84570382086c21941c18382089419c41c1888a13e402683b3080a213415e827d0899067e1ed822109ea13cc1db83bf077a10cc202847908ae0e7c21f87c90f7e1ffc3da84d921ea1aa40268283067105ae246847314c1030685b80c106fa0d92060c0c106e60dc475340c18cca40ea059c19f04e605aa02dc05b0166143c29440b3944602cc0608b6d05662bf2060c50f00b502ce04d899f1446010c0288e5c815b05fc0e5405b970e026c4cf8a23015a016c5c2882d0181016e056832d170e026c4cf805b16f20fc45118b6d0166107202dc05b015b2bf45c38b830136267c37583470a0a2d842b28045036a1c3451184a10572267495f8b7e80b702b45c2832d16da17040e08b8900b60b849258aa080b7) (ReplayFast.packedGroup 6 0x6ae4ed8bfb0566095c62f80d30b5a01c42738345079100a65fd81d9016e4d6401441a7811a0cf20c5c1a700d6299c159818b02aa2f5a0d3d2d517f5062e0c5816f0cd63db20c5c31701650616096812f17ae314417386ad0b8a062c5d9418387f6315a069c0d318ad057e082949d094a376a090c121008e01144b14121931a010c5094101a312458438f80c90b3613f2019c1e30066057a06ac0770a8902be4fd833113e901ae0c180af14322d040d38a9701aa01ac58a810100321864244862d037604841588b53169e06ac33f81c0820328640358b15020603540d38a97015e018c4c981ad168254bc59893bb10521ebc405801516a6070c0578a1900c61c24114922e80d703540578b41037e2d4c9da84d1030a2cc49c78173168202bc0df8b5309a24ed406a81a7152e060c50c80632a5e18ec59889ed02fa04040058b2100d6163c03d822b04160d2203dc07b069106fe06a81a7152e060c0d58063004608a42748e94835702bc5a084cb05a62d3a06ac1a7152e060c0578063030a2cc416e8b2101aa04041338b0302fa1154100858500c6264c0468183015e28645a08b53002a200c894823705f903560d593b501a906ae057818516620b7459081a70b0a2a5a06aca19162a040c0c293bb015e2cc416e8b210e12069c54b818300c6264c9648c410ea605f412887970fc601dc92982092946035411881970a861bbc2338b48830b069c0c24121815e018c4c98a19035a2d043e182b1274a03ac0908b52834f02bc50c8b41034e0b8416f8b311642084c58a94590a1e00620d3cb411432018c4c981a7065a4ffc5a941a7830628645a080f1019a051c05780631662069c59081ab044a04bc5a786ad27763db20d5c17d1eae01da0d3c0af14322d04598945f00321c240a394612ab6135c078835306924eea0c1c0af00c6264c50c81ad16820b6417982ff05ce2cc454b8b210e1203c426b945f025a1a040f388a706a6006411282010ebe4eec0be91c70c762ce404780dc815f2d6c18081a716622d6c0b78a9714322d04031899303062d4c9da8f09015e2c840aa93ba83072d6c0c186250169060e0d38b5b1432018c5a08b3102de2a5c0b9801909121c3c07881ab1432018c4c98b41034e2cc45ad816f152e05cc00c8489015e2d4c0be81830b5a22c419d84cd169d06ae114845c834f4b545ad418585f22a5a0c1c14700c6264c15d826c81df03bc86a88a8820b041492e41798b4e1f52005c00b03ba18720aec1f30c4d05660119362827f02143ee412b82560fec1fe8a7e825725ac1fc896882471f343d940f58b5a03d2088c5f90d4e0442085c17f23690356959832b01aa042a086c5ad0d9104160ae920282030b9c11040fb85620402072c47b02090266385846a80b7026c02d40038b46000a039c1b5021901961fe8268805f11c42c14029811e308a00cc01916aa0cb4130801916aa00a49258a988053051c017899500322d5494180fb00e600660148a9901322d74281860700322c8c03280e516b2048c978899482471a0409682df23d246ec1ff80710b1e1e8c179829081cb01940148a9900322c8c04c8b5d11a623442e787270b5604ac52e406581322d7400c8b2300522a6446988d1166609842e7802f132a16ac07280fb0b7211a403285ec81cb00a428180990c0e2d740728a98803300a428180990c0e2d7454c812300322ccc130802f132a03ec072401985ca234446980290a0602643038123160a06fc4ca801909d62d62091c09916ba00a4281860715324a041048b3304c20b840178995238e2cec1fa827323c5026604c8123027e05642818b590a82006a0acc72b0c6104fe091809916b249f4599813f04a60aec582413f8246056493e8b33143602645ac8029153206ac2818263027d056693e883f02ab364425386430c7e1a12091c02915322d0c2698b2301322d6409189952266203c3d892d5166618c416d91ea82472d0c5918029153249f450d8f091665026601789950e3200a454c8503143605545998b4320423c24591868d0c2a02bc41f84a704220262057c7152152203c3d880f109a606ac281927b073202bc091415585f613aa095c02f132a0fd48728b3a805304ac00d802905f22d64599863104a64844582412b825600bc1fc8b588247201c40287570ec2048c0bc815480e701cc5aa412b87f62652072c02f132a0b8418d407395322d0c017899500e6130c26b84cd249a076c5ae8b51030a2ccc2d3833b068a12e49ac83c905b20e4459d807107e2060a039cb431532286c3928073025604b40978b2316a21a5c26e84bf249a14540ed83a7030e11a459980e516ba512c41f826710f503962d382eb067501ce5a18a99143603c4392802f132a069c1378b5109ba493428a81db030a11a4599822516ba169c19d83450d6603941e482d90c261004038815900e6111a137cb431532286c078802f132a069c1378b5d0b4e0d14273834d078201c41c881550ebe1fbc9689305164509be54c8a1b04de0cb4599427585fe4b02139c0a90c62170c1778261005e265407d928304c200bc4ca80fb0b9e2d745998a9905c2234c4688b550c0e0fec8f0925b107e2c8c13382e700ed0986031826084df04bc1128b4284c32d644ca863107fa006a11eca190abe286a114c8491431089692e82e1250a0e4a110c13904ce2162107c3fb1821)) (q (ReplayFast.packedGroup 6 0x91c0cb8081010e090c100806b256a075c0ad8219042e1fa43ee8721054622740db933b039e040c06542ab815e083e319811c836f07e412e8a8e80db3c7403680368257083c0d540318bc60044018403d807a06dc39b406380c604aa028c06300a10496031812481a7018c069409b80c6026a05bc063016d035603180d48057018c01541f580c607d20f2c06303c90aa603188768243018c090404980c60122138c06304e1054e031815283ef018c0fb429f80c60a7a07cc06301f100f6031803c82a3018c0a8414580c60512153c0630f750a9603187d08547018c337429b80c60c8a14cc06305510a5e03186408527018c2c041a980c606a20d0c06303410a4603184c4851f018c2a2428d80c61682143c0630dfd06e603181b88503018c1a7427980c60a9a0dbc063036d09de03186b484e7018c210426f80c619b2102c063040909b6031887c84d7018c3ae416780c6059a134c0632905099e031863084c7018c29d415b80c6056a0bec06302f90986031933284a7018c9f7423780c64d9211ac063139d08c60318962845f018c4b5422b80c6266a114c06310d1089603188668443018c437421180c6263a0fec063130507ee031898483f3018c4b841ed80c626220f5c063136d079e031898683c7018c4ae41dd80c625ca0edc0631331076603189a28387018c4b041c180c625ba0dfc063131906ee03189dc8367018c4de41af80c627aa0d5c0631385069e03189908327018c4ab418f80c626820c6c06312b1062e0318968830b018c4b2418380c6256a0bfc06312d905ee031899682d3018c4bb416580c626020a5c06312a904ee03189b0818f018c4d740c580c62692058c06312bd025e03189c080eb018c4e2405780c6271a02ac06313c9014e03189668003014c0b480011d3216ac02a8e728003163c0b48053000239cc02a81650a921d6c149405580d618cc04b405382be173ca6483450f09000613e816900020d142d594c90f09000674783451d1204ec1a28e89018e05fc0668e9b088a05ec1da83451d12031c74d80cd088a3a6474790f502f60e443de874302fe130c64c8e2d1cbe02c42ec85dd00ea328402b8055029615d402980c50fee2004000815d1d21014e74c8e9b019a3a3c1a28e8921ea1edc40d817f018e11143da817b1cbe176428e86a3194215d42b98e2d0162177402b83910fae130c64c815d1d221b7c140844b095a1fc4029417b9d323a3c744817b1d1905fe0bf83451d1105fe74c8e8f1d2a03340638441101a1edc40d8e5f0a5609fc74d417b8a5a397a09dc14f1039009e0de813b09c20bfc0134175856646a2033c3c100ce0f220b5d48d059e09fc3c340f58c4a03d41ae4169868a40520afc345004640520aec203078904060f581ed02d502be91285ab004605741a2806129f60402049c0af111a024a0aec0230b5619dc04741498d020d620a0d1c703324ad2092c0d100c206a2087d0fd021d043692981690282028c39a92c08217157c2b180188107010c04140ff81fe332437c849a820b175403540fb81f607e40fd8eb281f739ec0fe8ffa81df1dfc0ae40dd854221ec1ef92791985034e1178988816f063c457818c81530cbc121409b9412118c4ab408f868a1df2028c17d003500d60788036800f0d1473a8e7b06ee0d8c01f80071ced00a61b18689007e00d473b400394ce034c014806b00062fec4ed804100a2026c62f80b718ba02a456c8c57011e184c07d40d38052037403540518136317c05b8c5d00d602a456c802913b62ecc533800317f6084c5eb82df025a1a040698c4b21f2097c16487a110160d5402840d38e0615946ff409b816e01ac0148a6700062fec17b80d31766026c014806b00062fec62e817b227a315a069c2f7031502de0698029016d0376001832d17f5034e2878bfa8153299c17c8bfb005202a205bca670153000c035409b8052276c1968182811f299c62e892f1262315c9d385b906aa2f5c403821305c61d5c5d9879d05621d240c94083836a0fec258810b0ea901461968c5680534bc45338bfb035e00a4628808318be48cc62b8715011e05bc56c90b9101e1ec405980510649020e041808f88d2299c9f3848d0ef6315a041c02918a219fc5fd87090d36299c0d780a9011e02cc03583250f561ebc3d487570f4a20c40418ad903b20b84267810502be03bc9e1408381062fec53382ff008e049407587290ace130c56d8c56811f2fec0288a668053299c5fd802900a30acc035402980a22b645fd808f18be0b840148a67035e026c3918175057e13749ac91d90f561ebc3d38c5d18461b9c3cc8095030a339c0818bb30d5a2f5c34080dc811f00a45338bfb035e138c39e823518ba1a0c30980b310561962014c4690052137413c40518276139422c402998ae1234533400393b60acc12b80d305660c5c0288ad9000600a40d590c50f5a05d2028c9db00820acc1ad8051105615c474140298566276c12b81b3062e06ac38482e102ea1ebc3d487a51062137c611935918a20414267867f0da2057a001c2b313b6095c0d98003218a1eb492e831f04d60c9462f82d905b631743808bd70c4a1a34086400393b606ec02082b304ae051c0d98317034e02dc02d808702fe023c61192d321b617341a38277189600a41d182d50e36139c2048149000611a436782d90a4d06ee159825701a5) (ReplayFast.packedGroup 6 0x29c008402983360fec140401f8ef20872003c50d06521b9c07f400180020d1473a400180023a1473d80070b560d04447810f002704742b8400780023a1410d8e5d238e0042000c01300c20004740843f01c238ac00f80011d0220343db881b02ee217a000c013001a032473c85770052016400983411c56001c8a18e870f6e206c86b800081930d04009805900520ed40038e871c56450c3dc882104fa038c73740078192001a02cc3410b1e038402c8e871c56004c014914302ba1ee4737882101c70444000c283000103860068012805339ec1a0801301c20de4309843900523a0a030c2891d0d001e003806080270d04077801301ea038a077c34101dd03d601b8e751c5603d48a187bd1cba1d0c2cc8e7a81df00dc73a80ef1d0e111487a87b90f6e208440d826504460002030c0611d063974068810481eb39d42228e8701df001c44840139cea004c070ce8700b3001c74183791cf5004e72b801301c200da009ce2b1cae01642bc8e75088a43d43bb85dd0f6a4364009937c81c309f41418e6f047e0002064ce2b1cea007c72e80ef019203843b88e5681df173c2ea8e83001615aa070ce2b1cea03248a180030f6e206c0708e872202038e10b800081c3001c91240c99cea39f434484310329030e24380c2818b189438b93b281770c0404dc0f50136083a052d4cb0479027e0058654813b0b7c0a4409b8b5614c2028c0af00a1025e005826680ff0b8403f408f8016054a019c29b07f200ca03ec3ff01c202ea03dc09b142d01e61fe83f9012d0096012816c80ef0cb4004406b83660ffc5fc403387f60592004c009094201aa004c5ab001607d4011801b068a086c8e3820f024a029401983a5033a0324004406b80d601dc2d5820e80ef01ac339800b0036008c2d580630512058a035c11700460d140b040578022002c2b8854302b10046008805704aa093403585ab0bda01a6005805c80af002c02b805d8046023a02bc0770016017402b801904de13ac03a405780ae1a6c02e801100ee01a4110922503da01ac89e832905f20c9c14986e70dca07e414c818706aa01f4401829f0f3e495415082a50342097c983406980ae1c0c0088077049e01a489e84eb05f206bc0b2828d004609a411783550bca201c16f83d103d6084c0634069a44a098a02bc05d00ee01a403c826302f2015a03cc4eb2aaa09da034c17b25aa07b202ec317244a05f2008c0af002201dc0be913d00ba167c0ec405d80ee05f489e800b040a004402e825b144e010403481f716c60fd435d8b7d00660272034c01102fa01a403b802300ba004412d8a27008200040be821305f22da416f85f080bb05f417c801102fa0174034d2d504ed01760ee818d0362002c102848f00220ae406285610e1a05f41aa84d5100e200c15383d10f3e1b6c31581db031e084c87c822b04be04b416f82c8802301a458081fd00ee002c00c801109d601ac1ff82992736200c3cf802d0bea4b54109832905f20c9c14b82a50dce2a240c38681025a0b7c95182c8805b4e6c403883d0f32123c38682b102064ec402e81d3122900460348b0103fa0fec04f8a8900f600b40be85ab00d22c0400580112a0a2bec00c81fd14121b4c0219085246a2bdc16e82e915f1004603d802d15f601a4580800b003207f42459301100e20f43ab855b00f22bdc50486d3246a1d1416e801127f22be204fc07b005a2bec0348b0100161b4c07b407b82fa16ac03b81c880d301dc89e806880ef0bcc034c0af02f900c6057806a805b2cd4583825102f500461998210801702bc005850f02f9002e0348011055600b4018800b01a205040ea83608063188413d81710a0e077c1e1834a801702bc016863b002218842db800b006201dc0f982ab022613f428780b302b60ebc011925702460a3c0dc849f00f6120c717402d80ee004431085b703e6143c15583af00d2184c057877901c60464068857d116e072c38087210402028c01682ff10b64b02034c0770022027c330866703e601a42e3873281c7197c33a8497041a18ba04fc2ab004602bc287815b0166121c755407780220aac378807703ae027c0d18732813f0d140578077256a0aac06886f1048e06448a3818904660d1c372911f02b6090c0cb80e300d6008c4488847050e06049a98711258641ca040c1b700d501de008808105ce09fc03b408181f6004415580810c02451c378869901de0834122809f01460d240f440fb80220aac34987330aae073a065c4e52a05020615594aa805b0a3c07c806b03ca087c85d81b680230aac9f480810022032c08482ab27d2020400880cb0e42008c1d7850f015e00b4151824501f60a0c314828f0bc903ee15593e9054609148e380810022032c390850f015e00b43bc815b00460ebc07c867308d209d401e80fb027e0e3415993e485470aac9f480810022032c390850f015e00b43bc8023075e03e410b85e5027e096412b82dd03d504fe96993af01f5032e9f48787092e08343f4402d8a1e02bc0f282ab27d2020400883af027e22740654011805a004443140cb8a1e02bc03581b7025a020415583af0ce611a43bc80cb00d606dc07c870502b602cc10f863501e20f3209fc2ab27d20bfc151813f04890a8e04081990ef20aac0e7c34502b1032e969933a810302bc28782ab075e03e406893e90f0e072c0f286810612))) (q (q (ReplayFast.packedGroup 6 0x46f43fb87b10109012601282310092001402984010806116c0c2402580be03540c5804900be02c400e804d0296009402791e301360702024c05f00920704033818b00fe02c400e80c703260a04211407f80be01240e0806700490126058804d000a014c0a5804900fe021606a925c809301340a580b105c20014029817f0092007430c80d501bd017e02f832d0315017e002805304624b540e080c7009a0a3402f81e32502084c0c68183061a16cc287817f0902036a02fd2d503820014029867f009a052c14682f305be524c286817e803b0014029804d02961324267818b00ce0702002c005004a0014063935907de070a002c0c7010a0704382801d031a16cc251804d02960894114808703160cb40588049019a0b8492e921b038a1ebc3d385930b221f4c894879f26b2070c04a823924e2080402f80d70a7a078c33d80050bf60242043c01d010a07040438098813b496440288310ec2200c3cf84d50d020b7c9c088a7228a097c075861305e60a2a04cc04d029602c4066804e810f143c04281c1009a052c92c8809104e00740c680c702fe02640c94085809a052c03381450316002434580c7003a06342d984e3018a041c0bf80cd1399007600e81c100ce062c004868b009a052c27180c5020e05fc058848b0602161c11884a103c6134c16d9028803b031c00e818b26b2070c2d88085009a052c043832d01620b840509152810f00740c5832d01a9021606383ef23f6070a00ec503004a01340a58085009e0074058408581aa0076026814b24b22014418876110061e7c26a828d045a4a040f181310d6e1e8c453938126fa1e0c042801d019e1d3a042c04d02960274287817e809b0be40b781c105fe0214118804d010e13a49468053099603547c3408782de070417c823101ce078c02680b1018e062c33c809f010d039e176810d0b0a033402680b1010f062c268802523c501360588307018e1c1416c82dd03c604440c5815109a2021c08b811301ce070c285885d0b620c7440191750d4244a4026855b0c9205fc08c8201041208e40c64119827205aa08bd2530199044e088818b09a2054405882dd03c6031c94f818d0b6600948ba80a18ac6064a043c0850312021c0a8818b01620b740f182d9060e031c38287dd026a063406680a10b66039c28585e110ba200c3509129009a08ec0e6829505fa060a088c0b105ba0442051c0a302861f72088c58503c5036e31680da81370b6404d40bd85f6026a057c565015d019e2d680bb2416062420484e7068a02f438d82410602188c366927902ae019c16a849c817b16b4180833a80d701ac15680bc821f05fc156813a81530f3c0544007a2ae001a082c00d0791004e0118013020904260428566820b03d41a281590436150c00840f5823e0d1407a94a68207038400d40ff802e0742057c10b0061015e0578056800702bc00140a5815e029207dc0af03c903e605781fe81ef02bc09540f5815e5322047c0af011d03be05780f881d302bc10a40b9815e02e2019c0af0065039e05781c681c702bc31940e1815e06a206ec0af02e502ce05780b2812f02bc04b40d5815e056a066c0af04c103260578234818f02bc11740c1815e2fc205ec0af150902de05781aa816b02bc5634081815e305a03ec0af146901c60578c0a80db02bc063406b815e2eea031c0af1499016e0578c0480b302bc60c4055815e0152025cfbb0d4e057a01ac0c100b247ca012c0af00c500862ac829c802f0214057801700420864111801100161b740af40178042005c10c8223004a09fc05780110d5e0352012c021002e08641118227001a026c008827f0c7a02f4aaa8387048a00f40c8819701d2009487c80dd09c65452012c0af107e00d40ad4021802e00840a7819e80430d14011888a802f02141a280af044e088c10c802500da020400180710042005c53581bb0096143c89e8c6118b6123c03e808d0d5e016a025c06d044e088c10c80250102008400b81bb14d62ffc011817516890086261822704460864012806d0102029c0068071076a01ac89e84dd015e006c00180210a320a44025813d07ee0f9c01183b917d205d45294021815e000c2eb8f81019a3dfc7c68f4b1eda017c87a802107561ed43de8f6721b21efc3a89489040e343c6418f8502660fdc8798ced036501ae0578003014e006c2eb84c309de09cc6fa873f015e09cc1e58279000601ac28c93d71f0221347a54081815e000c05380710d9e20d404d84c309ce0ed400d827904e6174c2eb91c7219e06440c4915d226e01ac9eb92e904e101b61a2800d044600947718edf0516039ca44860f0406137405783e703e90096057800b0022021401282190446003436e86af017a056c04b803d01e201b201ec03d015e0204563825702c9020612d825902d100f60578080804b0214057800d044e088c10c80c901c2004401e80b5011e08b405b828f20623d6c2ec8345004a405c1da869d203502de008804b027a0f5205ac223016900f60578097043200448e3800b0446089c05b933b275e00f412b8259010a12040b288ed09a603e49c7883505de0b6c0f540e18d5e0042064c0af0432088c001801102ce471c89e8272817b02bc00180110d5e059a009c0af0c66004a053c0a7004639aa053c0a7068a3e6a053c37b0035022e0f680470161018604580bc80b3) (ReplayFast.packedGroup 5 0xa0c144800d0046004c0088015012e035404780ab056e3b4c7438fdd005e06e2009c02b00260d14082402b805603d2019c023002203d2014c015091600a437d9269295e20fc15a809305c20b6c1258155141900a600a8033005203241fc83fb23f62b6c2648054805f01140238004804f0054059803d012e03bca2f80d48037006c00a82ff004e037441f828104ba042c01790f921e2032ca44402f80ba29cc7da402780360bfc08484a0803703f441f801b094212740de80270c8a4bfc08a845f0076155c09b803880370d1402e801500460374140825d23e5000e001823708d2140c080802302424ba40b78ecb0036130c000842d0e524afc13e81f080370ffc00a825d10ba488c21682dd27f22c741598a3c802b0054005802f009e006a00ac02f002a013e03c80f6802b008c05c805d002a3aca017c02f002b0054022808a805f01340174049804603d2017c04f005e01d41fe80b900ba0122027c023009e005415c8000809f02e402e802f000a0ff4759404d8046010600580f4805f000c0208063004600bc03884dd016e0054022806700b2121c75d84d7016a1a3c02e80b91d790106017807126b203040338041009a125405c404d816e008c017807126b203040268015008a019c020849500ba3aca020c063016e016c020800b01c9013605b83f126b20302017c003016e0054022806700b2132c0118063090e00bc04080dd00ba02e438186191d7e04a407884e9016900be031806700b219fc05b8015008a1c84026805b005e46ac05a404d8016018c2438023016e0054022804c808302dc02c808101f2000c30c8015016e0374031805900b6010423e401583da00c41fe80150c8e02e402e80d30093008c7594015803201241ad8b29165e012402981470062013c59a870503da283c0d680971186231400a8809218a034c041861b017e018407980ed01121cc2024c1ed00620ff40f68a0f00922c6c0278b35151e22740968097165203c41c987630eca1d5c86281ad015a030a027c0bb0031012601881ed07fa01442c38a0f012e07b40188b2d1652013c59787110906017c59a80d300e648c42018049164d017e0278009034a0062027c04f0b0a2a3a029c1ed07fa00c2027cb2d1652283c0338b350cfe006404b80d30046121c0178b2b009b12547334049965600c402481ed012e0d1c01883ff0e22283c0698023091a41cc041880701d61f041c5811b08a63abc2188b28809307b41ff87110092025c507861b011a0132024c1ed09160124231804da5a62bea024c647015d0096087826d000900763c68a9a800b012401280670382017c058804d003a0014029814b025e)) (q (ReplayFast.packedGroup 4 0x14006803300460174009800f01e9004e17f810d0372057a007c005004d003600c8003002a20b4018400582de000c018800501760064247800f03f2549440787b1126a0032007c0050176003c96a8003017600642478031002a049c0df806f1e12004415d80fa801f000c00c82b7001b4b5400a400580ce000c54a80bb167e03c400292d50335001603380bb20420032001c003006200140098a1707fe003c00f80bd143a00844fa809d141a4a040194021800654bc00fc00300264084052801f05f227d200fc0030062004c03d9281141a285c00283ff001e027496a8a1c8007004c50b80050062005406a800320420064052806500f6006c0144003802a004c50b8005006202ec50e955113ea000c0f082d90be600cc10494a3027a1bc4051824901c60462009c32d0046035407a400f836a06c4002400388fe000a006c03f000e00da005c03100d60ae4157807c800f004c234800d000e002413e8283004603ac07f800b0022082c95a80a90042005404b80d5107e007c007800103de069c0fd826b0059001e00680090506004c23480eb039a03fc00881990ef2001c00fc151002a025c06a80d9001e07ec12c806c801f095c12e8030801b0034196827d0046004c0058011002a025c06a9189056e0d14007801f03320c12006c32d00ce) (ReplayFast.packedGroup 3 0x3009a012401182850001000e1a280030046013402e800704fa0dac01a90f90009000e1a28023009a004c00b8001802a00340078003001200440058000802b013402e801502be0c640048000802f004c00b8023009a017430b88850fea53440a6801900ee555417c80a701d2012c00e4019829a013400d80928027008c10b805701e900163bc80048017002c12d802480230664019400f8d5e00ca006c7e7006500260178002800b0344001c00d065a003c011800d000a000c018825301c2040c00892810012010c154817b034e02740f3400980d2002475a8030801f0be4006c0230082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28325 : (runProg 6 (evenMask 217) (s28325,get4 s28325 0) p28325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28325 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7677 u92 92),(R u1 Z4 1)⟩,⟨Z1023,(R Z4915 u76 76),Z1023,Z1023⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6647 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4032,Z7790,(R u102 Z288 102)⟩,⟨(R u90 Z1324 90),(R Z5052 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2254,Z5883,Z2254,Z2254⟩,⟨(R u63 Z3128 63),(R Z6825 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R Z4488 u106 106),Z512,Z512⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5218 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6151,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7128,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),Z4765,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1834 36),(R Z5489 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),(R Z6479 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,(R Z7514 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7715 u104 104),(R u1 Z44 1)⟩,⟨(R u86 Z1112 86),(R Z4955 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2137,(R Z5819 u106 106),Z2137,Z2137⟩,⟨(R u90 Z2995 90),Z6695,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4112 u76 76),(R Z7831 u104 104),(R u79 Z341 79)⟩,⟨(R Z1390 u92 92),(R Z5095 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5994,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3186,Z6842,Z3186,Z3186⟩⟩,⟨⟨Z587,Z4636,Z587,Z587⟩,⟨Z1629,(R Z5255 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z6302 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7158,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4807,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R Z5601 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2783 86),Z6535,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3595,(R Z7534 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7741 u104 104),Z158⟩,⟨(R Z1176 u88 88),(R Z5001 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,Z5835,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z6765 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4208 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1456,Z5142,Z1456,Z1456⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨Z3217,Z6880,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z5295 u84 84) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2607 49),(R Z6362 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,Z7350,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z793 79),Z4855,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5656 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6562,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3654,Z7579,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,Z7765,(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),(R (R Z5036 u76 76) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,(R Z5852 u106 106),Z2237,Z2237⟩,⟨Z3100,(R Z6796 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),(R Z4344 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,Z5179,Z1516,Z1516⟩,⟨Z2378,Z6091,Z2378,Z2378⟩,⟨(R u63 Z3242 63),(R Z7090 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,(R Z4743 u76 76),Z710,Z710⟩,⟨Z1817,(R Z5436 u106 106),Z1817,Z1817⟩,⟨Z2665,(R Z6423 u104 104),Z2665,Z2665⟩,⟨Z3452,Z7478,Z3452,Z3452⟩⟩,⟨⟨Z963,Z4890,Z963,Z963⟩,⟨Z2022,Z5699,Z2022,Z2022⟩,⟨Z2883,Z6597,Z2883,Z2883⟩,⟨Z3715,(R (R Z7645 u92 92) u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7683 u92 92),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),(R (R Z4922 u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,Z5743,Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6655,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4048,(R Z7800 u104 104),(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5058 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2258,Z5915,Z2258,Z2258⟩,⟨(R u127 Z3152 127),Z6829,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4512,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5235 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6168,Z2477,Z2477⟩,⟨(R u63 Z3268 63),Z7132,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4773 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1838 36),(R Z5493 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2743 113),Z6494,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7519 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7723,(R u1 Z104 1)⟩,⟨(R u86 Z1122 86),(R Z4964 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2141,Z5823,Z2141,Z2141⟩,⟨Z3018,(R Z6717 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4140,Z7839,Z353⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨Z2316,(R Z6002 u104 104),Z2316,Z2316⟩,⟨Z3196,(R Z6849 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z591,(R Z4652 u106 106),Z591,Z591⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5261 u84 84) u106 106),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2534 113),(R Z6322 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7295 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4812,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5606,Z1911,Z1911⟩,⟨(R u86 Z2794 86),(R Z6544 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3615,(R (R Z7547 u88 88) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3873,(R Z7748 u104 104),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1181,(R Z5007 u76 76),Z1181,Z1181⟩,⟨Z2189,(R Z5839 u106 106),Z2189,Z2189⟩,⟨Z3080,Z6770,Z3080,Z3080⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4224 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1470,Z5146,Z1470,Z1470⟩,⟨Z2352,Z6042,Z2352,Z2352⟩,⟨Z3225,(R Z6949 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z676,Z4708,Z676,Z676⟩,⟨(R u36 Z1770 36),(R Z5300 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R Z7399 u88 88) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5661,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6574 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,Z7622,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3975 u76 76),Z7775,(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),(R (R Z5040 u76 76) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨Z3111,(R Z6803 u88 88),Z3111,Z3111⟩⟩,⟨⟨Z455,Z4364,Z455,Z455⟩,⟨(R u90 Z1532 90),Z5185,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2389 102),Z6110,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3250 127),Z7101,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,(R Z4747 u76 76),Z718,Z718⟩,⟨(R u36 Z1822 36),Z5451,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6442,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3458,(R Z7497 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4897,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2028 u104 104),(R Z5725 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2906 u104 104),Z6611,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3722,(R Z7649 u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7690 u104 104),(R u65 Z28 65)⟩,⟨(R u86 Z1058 86),(R (R Z4929 u76 76) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,Z5747,Z2109,Z2109⟩,⟨Z2961,Z6674,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R Z4072 u76 76),(R Z7819 u104 104),(R u15 Z315 15)⟩,⟨Z1344,(R (R Z5066 u84 84) u106 106),Z1344,Z1344⟩,⟨(R u36 Z2262 36),Z5970,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3163 127),Z6833,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5241 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2493,(R Z6246 u92 92),Z2493,Z2493⟩,⟨(R u63 Z3272 63),Z7141,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4780 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5503,Z1871,Z1871⟩,⟨Z2755,Z6510,Z2755,Z2755⟩,⟨Z3559,(R (R Z7524 u88 88) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,Z7732,(R u65 Z118 65)⟩,⟨Z1132,(R Z4986 u76 76),Z1132,Z1132⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R Z6734 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z366,(R Z4164 u106 106),Z366,Z366⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨Z2327,Z6010,Z2327,Z2327⟩,⟨Z3200,(R Z6864 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),(R Z4663 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5265 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6331,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z7315 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z765 15),Z4836,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),(R Z5633 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),Z6551,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R Z7555 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100),Z3878,(R Z7752 u104 104),(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100)⟩,⟨Z1190,(R Z5011 u76 76),Z1190,Z1190⟩,⟨Z2214,(R Z5844 u106 106),Z2214,Z2214⟩,⟨Z3091,Z6777,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),(R Z4245 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1495,Z5169,Z1495,Z1495⟩,⟨Z2360,Z6058,Z2360,Z2360⟩,⟨Z3229,(R Z6977 u92 92),Z3229,Z3229⟩⟩,⟨⟨Z690,Z4728,Z690,Z690⟩,⟨Z1783,(R Z5305 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6386 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7413,Z3420,Z3420⟩⟩,⟨⟨Z934,Z4880,Z934,Z934⟩,⟨Z1989,Z5683,Z1989,Z1989⟩,⟨Z2860,Z6582,Z2860,Z2860⟩,⟨Z3684,(R (R Z7636 u92 92) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z247,(R Z3984 u84 84),(R Z7779 u104 104),Z247⟩,⟨Z1277,(R Z5044 u76 76),Z1277,Z1277⟩,⟨Z2246,Z5863,Z2246,Z2246⟩,⟨(R Z3120 u92 92),Z6807,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z472,(R Z4444 u106 106),Z472,Z472⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨Z2401,Z6127,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R Z4751 u84 84),Z723,Z723⟩,⟨(R u36 Z1826 36),Z5460,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R Z6466 u92 92) u104 104),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3465,(R (R Z7504 u88 88) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z977,Z4901,Z977,Z977⟩,⟨(R u36 Z2037 36),Z5729,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6635 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3735,(R Z7656 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7698 u104 104),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z4934 u76 76) u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2130 u106 106),Z5751,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6680,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4096 u76 76) u106 106),(R Z7825 u104 104),(R u79 Z331 79)⟩,⟨Z1366,(R Z5071 u84 84),Z1366,Z1366⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5985,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3175,Z6837,Z3175,Z3175⟩⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨Z1617,(R Z5246 u84 84),Z1617,Z1617⟩,⟨(R Z2504 u104 104),Z6286,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),(R Z7153 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4800,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z5595,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6522,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,(R Z7528 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7737,(R u65 Z129 65)⟩,⟨Z1153,(R Z4990 u76 76),Z1153,Z1153⟩,⟨Z2150,Z5831,Z2150,Z2150⟩,⟨(R u127 Z3050 127),(R Z6741 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,Z4184,Z375,Z375⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨Z2342,Z6016,Z2342,Z2342⟩,⟨Z3209,Z6871,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6346,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7338 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),Z4848,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),Z5644,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),Z6556,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3637,(R Z7563 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,Z7758,(R u1 Z200 1)⟩,⟨Z1200,(R Z5032 u76 76),Z1200,Z1200⟩,⟨Z2223,(R Z5848 u106 106),Z2223,Z2223⟩,⟨Z3095,Z6782,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z5175 u106 106),Z1500,Z1500⟩,⟨(R Z2369 u38 38),(R Z6075 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),Z7081,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R Z4736 u76 76),Z695,Z695⟩,⟨(R Z1812 u100 100),(R Z5310 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,(R Z6398 u88 88),Z2645,Z2645⟩,⟨Z3436,(R Z7437 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z940,(R Z4885 u106 106),Z940,Z940⟩,⟨Z2001,(R Z5692 u106 106),Z2001,Z2001⟩,⟨Z2875,Z6588,Z2875,Z2875⟩,⟨Z3701,(R Z7640 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4008,Z7783,(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1320 90),(R Z5048 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2250 36),Z5867,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3124,(R Z6821 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),Z4464,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u86 Z1540 86),(R Z5210 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7121 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4760,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1830 36),(R Z5481 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2707 49),(R Z6474 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R (R Z7509 u88 88) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z987,(R Z4909 u76 76),Z987,Z987⟩,⟨(R u36 Z2047 36),(R Z5734 u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2921 49),(R Z6640 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3742,(R (R Z7668 u92 92) u104 104),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7679 u92 92),(R u1 Z6 1)⟩,⟨(R Z1045 u22 22),(R Z4917 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2084,Z5739,Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6651 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4036,Z7793,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5053 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2255,Z5891,Z2255,Z2255⟩,⟨(R u63 Z3136 63),(R Z6826 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1546 86),(R Z5219 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2454,Z6155,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7129,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4769 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1835 36),(R Z5490 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2732 113),(R Z6483 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R (R Z7515 u88 88) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7716 u104 104),Z88⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4959 u76 76) u106 106),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2138,(R Z5820 u106 106),Z2138,Z2138⟩,⟨(R u90 Z2998 90),Z6703,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u76 76),Z7833,(R u79 Z343 79)⟩,⟨(R Z1392 u92 92),Z5096,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z5995,Z2295,Z2295⟩,⟨Z3188,Z6843,Z3188,Z3188⟩⟩,⟨⟨Z588,Z4640,Z588,Z588⟩,⟨Z1630,(R Z5256 u84 84),Z1630,Z1630⟩,⟨(R u113 Z2530 113),Z6306,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7162,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,Z4809,Z758,Z758⟩,⟨(R u102 Z1900 102),Z5603,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),Z6538,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z7536 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3864,Z7742,(R u36 Z159 36)⟩,⟨(R Z1177 u88 88),(R Z5004 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,Z5836,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6767 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4209 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1464,Z5143,Z1464,Z1464⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨Z3220,Z6881,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R (R Z5296 u84 84) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2609 49),(R Z6363 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,Z7358,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z794 79),Z4856,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5657,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6563,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3656,(R Z7590 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3946 u106 106),Z7767,(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R (R Z5037 u76 76) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨Z3105,(R Z6797 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),Z4352,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1527 90),Z5180,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2382 102),Z6094,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3247 63),(R Z7091 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z714,(R (R Z4744 u76 76) u106 106),Z714,Z714⟩,⟨(R u36 Z1819 36),Z5440,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2666 36),Z6430,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3454,Z7485,Z3454,Z3454⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4894,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2024 u104 104),Z5704,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2884,Z6599,Z2884,Z2884⟩,⟨Z3716,(R Z7646 u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7684 u92 92),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),(R (R Z4924 u76 76) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,Z5744,Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u76 76),(R Z7802 u104 104),(R u15 Z305 15)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5060 u84 84),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u36 Z2259 36),Z5931,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3153 127),Z6830,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4524,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5236 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z6234,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z7133,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4776 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1840 36),Z5494,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2745 113),Z6495,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R Z7520 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,Z7724,(R u65 Z115 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4980 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2142,Z5824,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z6719 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z356,Z4144,Z7845,Z356⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨Z2318,(R Z6003 u104 104),Z2318,Z2318⟩,⟨Z3197,Z6851,Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4656 u106 106),Z618,Z618⟩,⟨(R Z1656 u88 88),(R Z5262 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),(R Z6323 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,(R (R Z7308 u88 88) u92 92),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z762 15),Z4826,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5607,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6546,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3616,(R (R Z7549 u88 88) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z3874,(R Z7749 u104 104),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1187,(R Z5008 u76 76),Z1187,Z1187⟩,⟨Z2205,(R Z5840 u106 106),Z2205,Z2205⟩,⟨Z3085,(R Z6772 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4232 u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨Z2354,(R Z6046 u88 88),Z2354,Z2354⟩,⟨Z3226,(R Z6954 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z682,Z4712,Z682,Z682⟩,⟨(R u36 Z1771 36),(R Z5301 u84 84),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2623 113),(R Z6378 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7400 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4877,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6575 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3668,Z7629,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3976 u76 76),(R Z7776 u104 104),(R u65 Z238 65)⟩,⟨(R u90 Z1265 90),(R (R Z5041 u76 76) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2243,Z5857,Z2243,Z2243⟩,⟨Z3114,(R Z6804 u88 88),Z3114,Z3114⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R u90 Z1533 90),Z5186,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2390,(R Z6114 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7106,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,(R Z4748 u76 76),Z720,Z720⟩,⟨(R u36 Z1823 36),Z5453,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6450 u92 92),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3460,(R Z7500 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z969 u81 81),Z4898,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2029,Z5726,Z2029,Z2029⟩,⟨(R Z2907 u88 88),Z6619,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3726,(R Z7651 u92 92),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,Z7693,(R u65 Z30 65)⟩,⟨Z1063,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1063,Z1063⟩,⟨Z2121,Z5748,Z2121,Z2121⟩,⟨Z2965,Z6675,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R Z7822 u104 104),(R u15 Z318 15)⟩,⟨Z1345,(R Z5067 u84 84),Z1345,Z1345⟩,⟨Z2265,(R Z5974 u88 88),Z2265,Z2265⟩,⟨(R u127 Z3164 127),Z6834,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4540,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2496,Z6250,Z2496,Z2496⟩,⟨(R u63 Z3273 63),Z7144,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4781 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z5506,Z1885,Z1885⟩,⟨Z2764,Z6511,Z2764,Z2764⟩,⟨Z3560,(R Z7525 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7734 u104 104),(R u65 Z126 65)⟩,⟨Z1133,(R Z4987 u76 76),Z1133,Z1133⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6736 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,Z4172,Z369,Z369⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨Z2328,Z6011,Z2328,Z2328⟩,⟨Z3201,(R Z6866 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R Z4664 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6338,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z7317 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1958 102),(R Z5635 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2815 63),Z6552,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R Z7556 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3879,(R Z7753 u104 104),Z194⟩,⟨Z1191,(R (R Z5029 u76 76) u106 106),Z1191,Z1191⟩,⟨Z2217,(R Z5845 u106 106),Z2217,Z2217⟩,⟨Z3092,Z6778,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z424 1),(R Z4247 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1496,Z5170,Z1496,Z1496⟩,⟨Z2361,Z6062,Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z6981 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨Z1791,(R Z5307 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R Z6390 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7417,Z3432,Z3432⟩⟩,⟨⟨Z935,Z4881,Z935,Z935⟩,⟨Z1990,(R Z5688 u106 106),Z1990,Z1990⟩,⟨Z2871,Z6583,Z2871,Z2871⟩,⟨Z3686,(R Z7637 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3992,(R Z7780 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,(R Z5045 u76 76),Z1280,Z1280⟩,⟨(R u36 Z2247 36),Z5864,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3121 u92 92),(R Z6818 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z474,Z4452,Z474,Z474⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5191,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7112 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4753,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1827 36),Z5461,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2701 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R (R (R Z7505 u88 88) u92 92) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z978,Z4902,Z978,Z978⟩,⟨Z2038,Z5730,Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6636 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3738,(R Z7657 u92 92),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,Z7711,(R u1 Z39 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z4935 u76 76) u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z2131 u106 106),Z5752,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R Z7826 u104 104),(R u79 Z334 79)⟩,⟨Z1382,(R Z5072 u84 84),Z1382,Z1382⟩,⟨(R (R Z2291 u76 76) u106 106),Z5986,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3177,Z6838,Z3177,Z3177⟩⟩,⟨⟨Z580,(R Z4624 u106 106),Z580,Z580⟩,⟨Z1623,(R Z5247 u84 84),Z1623,Z1623⟩,⟨(R Z2505 u104 104),Z6290,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7154 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4801,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),Z5596,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6526,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3578,(R Z7529 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,Z7738,(R u65 Z130 65)⟩,⟨Z1154,(R Z4991 u76 76),Z1154,Z1154⟩,⟨Z2151,Z5832,Z2151,Z2151⟩,⟨(R u127 Z3051 127),Z6742,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,Z4188,Z377,Z377⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2343,Z6018,Z2343,Z2343⟩,⟨Z3211,Z6874,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),Z4680,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6350 u88 88),Z2594,Z2594⟩,⟨Z3372,(R Z7340 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),Z4851,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1968 102),Z5650,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,(R Z7565 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,Z7759,(R u1 Z201 1)⟩,⟨Z1201,(R Z5033 u76 76),Z1201,Z1201⟩,⟨Z2224,(R Z5849 u106 106),Z2224,Z2224⟩,⟨Z3096,(R Z6793 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R Z5176 u106 106),Z1503,Z1503⟩,⟨(R Z2370 u38 38),Z6078,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),(R (R Z7083 u88 88) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,(R Z4738 u76 76),Z696,Z696⟩,⟨(R Z1813 u100 100),(R Z5311 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6410,Z2647,Z2647⟩,⟨Z3437,Z7443,Z3437,Z3437⟩⟩,⟨⟨Z941,(R Z4886 u106 106),Z941,Z941⟩,⟨Z2002,Z5693,Z2002,Z2002⟩,⟨Z2878,Z6590,Z2878,Z2878⟩,⟨Z3703,(R Z7641 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4020,Z7786,(R u86 Z281 86)⟩,⟨(R u90 Z1321 90),(R Z5049 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2251 36),Z5868,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3125 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4468,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1541 86),(R Z5211 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6147,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z7123,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4761 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1831 36),Z5484,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2712 49),(R Z6475 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R (R Z7510 u88 88) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z988,(R Z4910 u76 76),Z988,Z988⟩,⟨(R u36 Z2048 36),(R Z5735 u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2927 49),(R Z6642 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3743,(R (R Z7670 u92 92) u104 104),Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7680 u92 92),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z4919 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2089,Z5740,Z2089,Z2089⟩,⟨(R u113 Z2947 113),(R Z6652 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4040,Z7795,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5054 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u36 Z2256 36),Z5903,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3140 63),(R Z6827 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4500,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1553,(R Z5220 u84 84),Z1553,Z1553⟩,⟨Z2475,Z6159,Z2475,Z2475⟩,⟨(R u63 Z3266 63),(R Z7130 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4771 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1836 36),(R Z5491 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2738 113),(R Z6486 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R Z7516 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R Z7717 u104 104),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4960 u76 76),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2139,(R Z5821 u106 106),Z2139,Z2139⟩,⟨(R u90 Z3004 90),Z6705,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4120 u76 76),Z7834,(R u79 Z344 79)⟩,⟨Z1393,Z5097,Z1393,Z1393⟩,⟨Z2300,Z5996,Z2300,Z2300⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩,⟨⟨Z589,Z4644,Z589,Z589⟩,⟨Z1631,(R Z5257 u84 84),Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z6310,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z7166,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4810,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),Z5604,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6539,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3613,(R Z7545 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,Z7744,(R u36 Z160 36)⟩,⟨(R Z1179 u88 88),(R (R Z5005 u76 76) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z5837,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6768,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4211 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1465,Z5144,Z1465,Z1465⟩,⟨Z2349,Z6031,Z2349,Z2349⟩,⟨Z3222,(R (R Z6947 u88 88) u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z660 79),Z4700,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R Z5297 u84 84) u106 106),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R u49 Z2610 49),(R Z6370 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z7378 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z810 u76 76),Z4857,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5659,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6566,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7596,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3970,(R Z7769 u104 104),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R (R Z5038 u76 76) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2240,Z5854,Z2240,Z2240⟩,⟨Z3108,(R (R Z6799 u88 88) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4356,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1528 86),Z5183,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u102 Z2383 102),Z6098,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),(R Z7092 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R Z4745 u76 76),Z715,Z715⟩,⟨(R u36 Z1820 36),Z5443,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2667 36),Z6431,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3455,(R (R Z7489 u88 88) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4895,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2025 u104 104),Z5706,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2885,(R Z6603 u104 104),Z2885,Z2885⟩,⟨Z3718,(R Z7647 u92 92),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7687 u92 92),(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),(R (R Z4925 u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,Z5745,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6663,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4056 u76 76) u84 84),Z7804,(R u15 Z308 15)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨(R u36 Z2260 36),Z5935,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3154 127),Z6831,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4528 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5239 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R Z6238 u88 88),Z2479,Z2479⟩,⟨(R u63 Z3270 63),Z7136,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4777 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1842 36),Z5499,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2750,(R Z6506 u104 104),Z2750,Z2750⟩,⟨Z3555,(R Z7521 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,Z7729,(R u65 Z116 65)⟩,⟨Z1129,(R Z4983 u76 76),Z1129,Z1129⟩,⟨Z2143,Z5825,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z357,Z4148,Z7846,Z357⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2319,(R Z6004 u104 104),Z2319,Z2319⟩,⟨Z3198,Z6853,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),(R Z4660 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5263 u84 84),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),Z6326,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7309 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),Z4833,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),Z5626,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6547,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3617,(R (R Z7551 u88 88) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3875,(R Z7750 u104 104),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1188,(R Z5009 u76 76),Z1188,Z1188⟩,⟨Z2209,(R Z5841 u106 106),Z2209,Z2209⟩,⟨Z3086,Z6774,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R Z4240 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨Z2355,Z6050,Z2355,Z2355⟩,⟨Z3227,(R Z6956 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨(R u36 Z1772 36),(R Z5303 u84 84),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2624 113),(R Z6382 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7407 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z917,Z4878,Z917,Z917⟩,⟨Z1978,(R Z5680 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R Z6576 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R Z7633 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R Z7777 u104 104),(R u65 Z239 65)⟩,⟨(R u90 Z1267 90),(R Z5042 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2244 36),Z5858,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3118,(R Z6805 u88 88),Z3118,Z3118⟩⟩,⟨⟨Z463,Z4428,Z463,Z463⟩,⟨(R u86 Z1534 86),Z5187,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u102 Z2394 102),(R Z6122 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),(R Z7107 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R Z4749 u76 76),Z721,Z721⟩,⟨(R u36 Z1824 36),(R Z5457 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6454 u92 92),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3462,(R (R Z7501 u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z975,Z4899,Z975,Z975⟩,⟨(R u36 Z2035 36),Z5727,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6631 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3729,(R (R Z7653 u92 92) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,Z7694,(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R (R Z4931 u76 76) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,Z5749,Z2122,Z2122⟩,⟨Z2966,Z6678,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),(R Z4080 u76 76),(R Z7823 u104 104),(R u15 Z320 15)⟩,⟨Z1350,(R Z5069 u84 84),Z1350,Z1350⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨(R u127 Z3165 127),Z6835,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5244 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u104 104),Z6254,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),Z7146,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4782 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5507,Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),Z6514,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3561,(R Z7526 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,Z7735,(R u65 Z127 65)⟩,⟨Z1141,(R Z4988 u76 76),Z1141,Z1141⟩,⟨Z2148,Z5829,Z2148,Z2148⟩,⟨(R u127 Z3045 127),Z6737,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z372,Z4176,Z372,Z372⟩,⟨Z1412,(R Z5131 u106 106),Z1412,Z1412⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3203,(R Z6867 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),(R Z4668 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6339,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7332 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R Z4842 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1959 102),Z5638,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2820 63),Z6553,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,(R Z7558 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,Z7754,(R u1 Z195 1)⟩,⟨Z1192,(R Z5030 u76 76),Z1192,Z1192⟩,⟨Z2218,(R Z5846 u106 106),Z2218,Z2218⟩,⟨Z3093,(R Z6779 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R Z4248 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z5173 u106 106),Z1497,Z1497⟩,⟨Z2364,Z6063,Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z6985 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,(R Z4733 u76 76),Z693,Z693⟩,⟨Z1808,(R Z5308 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6394 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,Z7422,Z3433,Z3433⟩⟩,⟨⟨Z936,Z4882,Z936,Z936⟩,⟨Z1993,(R Z5689 u106 106),Z1993,Z1993⟩,⟨Z2872,Z6584,Z2872,Z2872⟩,⟨Z3688,(R Z7638 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4000,(R Z7781 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),(R Z5046 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2248,Z5865,Z2248,Z2248⟩,⟨(R Z3122 u92 92),(R Z6819 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z477,Z4456,Z477,Z477⟩,⟨(R u90 Z1538 90),Z5192,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7117 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4756,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),Z5462,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2705 49),(R Z6470 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,(R (R Z7506 u88 88) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z979,(R (R Z4904 u76 76) u84 84),Z979,Z979⟩,⟨Z2039,Z5731,Z2039,Z2039⟩,⟨Z2912,(R Z6638 u104 104),Z2912,Z2912⟩,⟨Z3739,(R (R Z7660 u92 92) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7713 u104 104),(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),(R (R Z4936 u76 76) u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2133 u106 106),(R Z5817 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2989 u26 26),Z6686,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R Z7827 u104 104),(R u79 Z335 79)⟩,⟨(R Z1388 u92 92),Z5090,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5990,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3182,Z6839,Z3182,Z3182⟩⟩,⟨⟨Z581,Z4628,Z581,Z581⟩,⟨Z1624,(R (R Z5251 u84 84) u106 106),Z1624,Z1624⟩,⟨(R u49 Z2510 49),(R Z6294 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3294 127),(R Z7155 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4802,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z5597,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z6530,Z2781,Z2781⟩,⟨Z3579,(R Z7530 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7739,Z139⟩,⟨Z1167,(R (R Z4995 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2152,Z5833,Z2152,Z2152⟩,⟨(R u127 Z3056 127),Z6744,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,(R Z4196 u84 84),Z378,Z378⟩,⟨Z1452,Z5140,Z1452,Z1452⟩,⟨Z2344,Z6019,Z2344,Z2344⟩,⟨Z3214,Z6875,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5292 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R Z7341 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),(R Z4852 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1969 102),Z5652,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),Z6559,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7566 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,Z7760,(R u1 Z206 1)⟩,⟨Z1202,(R Z5034 u76 76),Z1202,Z1202⟩,⟨Z2229,(R Z5850 u106 106),Z2229,Z2229⟩,⟨Z3097,(R (R Z6794 u88 88) u92 92),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z441 65),Z4340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z5177 u106 106),Z1504,Z1504⟩,⟨(R u102 Z2376 102),Z6082,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3239 63),(R Z7085 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,(R Z4739 u76 76),Z697,Z697⟩,⟨(R Z1814 u100 100),(R Z5312 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z6411,Z2658,Z2658⟩,⟨Z3439,Z7452,Z3439,Z3439⟩⟩,⟨⟨Z960,(R Z4888 u106 106),Z960,Z960⟩,⟨Z2015,Z5694,Z2015,Z2015⟩,⟨Z2880,Z6591,Z2880,Z2880⟩,⟨Z3704,(R Z7642 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4024 u106 106),Z7787,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5050 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2252,Z5869,Z2252,Z2252⟩,⟨(R u63 Z3126 63),(R Z6823 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4472,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1542,(R (R Z5215 u84 84) u106 106),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7124,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4763,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1832 36),Z5485,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),(R Z6476 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R (R Z7511 u88 88) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z989,(R Z4913 u76 76),Z989,Z989⟩,⟨(R u36 Z2049 36),(R Z5736 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2932 49),(R Z6643 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R (R Z7672 u92 92) u104 104),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7681 u92 92),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z4920 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z5742,Z2096,Z2096⟩,⟨(R u113 Z2952 113),Z6654,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4044,(R Z7799 u104 104),Z300⟩,⟨(R u90 Z1333 90),(R Z5056 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u36 Z2257 36),(R Z5907 u92 92),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3151 127),(R Z6828 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4504,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5221 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,Z6162,Z2476,Z2476⟩,⟨(R u63 Z3267 63),Z7131,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4772 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1837 36),(R Z5492 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2739 113),(R Z6490 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z7518 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,Z7722,(R u1 Z100 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4963 u76 76),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2140,(R Z5822 u106 106),Z2140,Z2140⟩,⟨(R (R Z3012 u106 106) u114 114),Z6710,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4124 u84 84),Z7836,(R u79 Z346 79)⟩,⟨Z1399,Z5099,Z1399,Z1399⟩,⟨Z2312,Z5998,Z2312,Z2312⟩,⟨Z3195,Z6845,Z3195,Z3195⟩⟩,⟨⟨Z590,Z4648,Z590,Z590⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5260 u84 84),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2532 113),Z6311,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z7169,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4811,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),Z5605,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R Z6543 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3614,(R (R Z7546 u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,Z7747,(R u36 Z161 36)⟩,⟨(R Z1180 u88 88),(R Z5006 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2159,(R Z5838 u106 106),Z2159,Z2159⟩,⟨Z3071,Z6769,Z3071,Z3071⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4212 u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1468,Z5145,Z1468,Z1468⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨Z3224,(R Z6948 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1765,(R Z5299 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7380 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),Z5660,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),Z6567,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R Z7613 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3973 u76 76),Z7770,(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),(R (R Z5039 u76 76) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨Z3109,(R Z6801 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),Z4360,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5184,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u102 Z2388 102),Z6106,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3249 127),(R Z7094 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z716,(R Z4746 u76 76),Z716,Z716⟩,⟨(R u36 Z1821 36),(R Z5447 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2678,Z6439,Z2678,Z2678⟩,⟨Z3456,(R Z7490 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4896,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2027 u104 104),Z5707,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,Z6610,Z2886,Z2886⟩,⟨Z3719,(R Z7648 u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,Z7688,(R u65 Z27 65)⟩,⟨(R u86 Z1057 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,Z5746,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6667,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),Z7814,(R u15 Z309 15)⟩,⟨Z1343,(R Z5062 u84 84),Z1343,Z1343⟩,⟨Z2261,Z5939,Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R Z6832 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2492,Z6242,Z2492,Z2492⟩,⟨(R u63 Z3271 63),Z7139,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4778 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1843 36),Z5502,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2753,(R Z6507 u104 104),Z2753,Z2753⟩,⟨Z3557,(R Z7522 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,Z7730,(R u65 Z117 65)⟩,⟨Z1130,(R (R Z4984 u76 76) u106 106),Z1130,Z1130⟩,⟨Z2144,Z5826,Z2144,Z2144⟩,⟨(R u63 Z3031 63),Z6726,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,Z4160,Z7847,Z365⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨Z2326,Z6007,Z2326,Z2326⟩,⟨Z3199,(R Z6863 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R Z4661 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z5264 u84 84),Z1659,Z1659⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6330,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3318,(R Z7310 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),Z4835,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z5628,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,Z6548,Z2806,Z2806⟩,⟨Z3618,(R Z7553 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),Z3876,(R Z7751 u104 104),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨Z1189,(R Z5010 u76 76),Z1189,Z1189⟩,⟨Z2212,(R Z5843 u106 106),Z2212,Z2212⟩,⟨Z3087,Z6776,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),(R Z4244 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,Z5168,Z1494,Z1494⟩,⟨Z2358,(R Z6054 u92 92),Z2358,Z2358⟩,⟨Z3228,(R Z6971 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨Z1782,(R Z5304 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R Z6383 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z7410 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z922,Z4879,Z922,Z922⟩,⟨Z1980,Z5681,Z1980,Z1980⟩,⟨Z2859,Z6579,Z2859,Z2859⟩,⟨Z3683,(R Z7634 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z244,(R Z3983 u84 84),(R Z7778 u104 104),Z244⟩,⟨(R u90 Z1268 90),(R Z5043 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2245,Z5859,Z2245,Z2245⟩,⟨(R Z3119 u92 92),(R Z6806 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z470,Z4440,Z470,Z470⟩,⟨(R u86 Z1535 86),Z5189,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2397 u106 106),Z6126,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7108 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R Z4750 u76 76),Z722,Z722⟩,⟨(R u36 Z1825 36),Z5458,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6455 u92 92),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3463,(R (R Z7502 u88 88) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z976,Z4900,Z976,Z976⟩,⟨(R u36 Z2036 36),Z5728,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6632 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3733,(R Z7655 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3774,Z7696,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z4933 u76 76) u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2125,Z5750,Z2125,Z2125⟩,⟨Z2976,Z6679,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),(R Z7824 u104 104),(R u79 Z328 79)⟩,⟨Z1364,(R Z5070 u84 84),Z1364,Z1364⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5982 u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3166 127),Z6836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4548,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,(R Z5245 u84 84),Z1606,Z1606⟩,⟨(R Z2502 u104 104),(R Z6267 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3291 127),(R Z7152 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4783 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z5587,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6519,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3572,(R Z7527 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7736,(R u65 Z128 65)⟩,⟨Z1150,(R Z4989 u76 76),Z1150,Z1150⟩,⟨Z2149,Z5830,Z2149,Z2149⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z374,Z4180,Z374,Z374⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨Z2338,Z6015,Z2338,Z2338⟩,⟨Z3208,Z6870,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R Z4672 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6342,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7333 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),Z4846,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1960 102),Z5643,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2823 63),Z6555,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3635,(R Z7562 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,Z7755,(R u1 Z199 1)⟩,⟨Z1199,(R Z5031 u76 76),Z1199,Z1199⟩,⟨Z2219,(R Z5847 u106 106),Z2219,Z2219⟩,⟨Z3094,(R Z6781 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R Z5174 u106 106),Z1499,Z1499⟩,⟨Z2367,(R Z6074 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z7017 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R (R Z4734 u76 76) u84 84),Z694,Z694⟩,⟨Z1809,(R Z5309 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6395 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z7434,Z3434,Z3434⟩⟩,⟨⟨Z937,(R Z4884 u106 106),Z937,Z937⟩,⟨Z1999,(R Z5690 u106 106),Z1999,Z1999⟩,⟨Z2873,Z6587,Z2873,Z2873⟩,⟨Z3697,(R Z7639 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4004,Z7782,(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5047 u76 76),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2249,Z5866,Z2249,Z2249⟩,⟨(R Z3123 u92 92),(R Z6820 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z480 u26 26),Z4460,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1539 90),(R Z5209 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7118,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4757,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1829 36),Z5463,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2706 49),(R Z6471 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R (R Z7507 u88 88) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z980,(R Z4908 u76 76),Z980,Z980⟩,⟨Z2040,(R Z5733 u106 106),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6639 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3741,(R Z7663 u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7714 u104 104),(R u1 Z42 1)⟩,⟨(R u86 Z1111 86),(R Z4953 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2134 u106 106),(R Z5818 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2990 u26 26),Z6691,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4108 u76 76),(R Z7829 u104 104),(R u79 Z340 79)⟩,⟨(R Z1389 u92 92),Z5091,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5991,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3185,(R Z6841 u104 104),Z3185,Z3185⟩⟩,⟨⟨Z585,Z4632,Z585,Z585⟩,⟨Z1627,(R Z5254 u84 84),Z1627,Z1627⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7157 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4806 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5600,Z1897,Z1897⟩,⟨(R u102 Z2782 102),Z6534,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3589,(R (R Z7532 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7740,Z141⟩,⟨Z1171,(R Z4997 u76 76),Z1171,Z1171⟩,⟨Z2153,Z5834,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z379,(R Z4204 u84 84),Z379,Z379⟩,⟨Z1454,(R Z5141 u106 106),Z1454,Z1454⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨Z3215,Z6878,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),Z4688,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5294 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6358 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,(R Z7346 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z792 79),Z4854,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1970 102),Z5655,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),Z6560,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,Z7578,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,Z7762,(R u1 Z213 1)⟩,⟨Z1235,(R Z5035 u76 76),Z1235,Z1235⟩,⟨Z2236,(R Z5851 u106 106),Z2236,Z2236⟩,⟨Z3099,(R Z6795 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),(R Z4341 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z5178,Z1510,Z1510⟩,⟨Z2377,Z6083,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R Z7089 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4740 u76 76),Z704,Z704⟩,⟨(R Z1815 u100 100),Z5431,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6422 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3451,(R Z7469 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z961,Z4889,Z961,Z961⟩,⟨Z2016,Z5698,Z2016,Z2016⟩,⟨Z2882,Z6592,Z2882,Z2882⟩,⟨Z3706,(R Z7643 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4028,Z7788,(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5051 u76 76),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u36 Z2253 36),Z5870,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3127 63),(R Z6824 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),Z4484,(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5216 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6150,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7127,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4764,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1833 36),(R Z5488 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),(R Z6477 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R Z7512 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z990,(R (R Z4914 u76 76) u106 106),Z990,Z990⟩,⟨Z2050,(R Z5737 u106 106),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z6646 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R Z7673 u92 92),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28325 ok28325)
