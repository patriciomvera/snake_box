import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 891816085010481164) (lf 57349)) (node (lf 1400995) (lf 900822189719633936) (lf 1400995) (lf 1400995)) (node (lf 128107668906183) (lf 8265105214304626065460) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 1004396186532397094) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907719) (lf 3195235) (lf 7453232293481722200100) (lf 9731907719)) (node (lf 16040452239) (lf 918844285615964188) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 1638524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 103360469008444) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 100066497314856) (lf 6936777505910978658346) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 918839882200645672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 127556167467103) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130793) (lf 118760074313808) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537050976269) (lf 117661167542358) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565801365660) (lf 123158724870188) (lf 105565801365660) (lf 105565801365660)) (node (lf 1843297) (lf 127556167467020) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 6567788562548890320904) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3211591) (lf 134148203872268) (lf 1204363)) (node (lf 25841275035655) (lf 7896134284241535614992) (lf 25841275035655) (lf 25841275035655)) (node (lf 58829979607051) (lf 13423296570) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803303) (lf 972882534013272102) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3309941) (lf 7231970443788607258660) (lf 13624500363)) (node (lf 32439284424723) (lf 117658213859356) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147925139) (lf 100060054863916) (lf 8560136024794692288562) (lf 12147925139)) (node (lf 16711688373) (lf 1008918473160097832) (lf 16711688373) (lf 16711688373)) (node (lf 104576584825608357357961242) (lf 891787499385962504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1098993765584724050) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224596) (lf 14362001443) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12953559201) (lf 16643981356) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564909216) (lf 891794096455729172) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 8560090965708674318344) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 9002758786880050085908) (lf 10000343173)) (node (lf 57727112241161) (lf 927827290380107804) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 1004413778987139114) (lf 1958123) (lf 1958123))) (node (node (lf 5301723147) (lf 3408255) (lf 945846087204864036) (lf 5301723147)) (node (lf 33538661834773) (lf 13422133288) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316468) (lf 1099000917779185732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 13087703092) (lf 8560181066288524214332) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 819750793317302316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 738665108095467528) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 900805697044971536) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 918844286823923758) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 1098983322371915796) (lf 1892515) (lf 1892515)) (node (lf 3227927) (lf 747678904554258444) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 8117414150532183326740) (lf 9597689991)) (node (lf 1053937981793255562) (lf 7084360458003596869660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1008918480139583564) (lf 1695823) (lf 1695823)) (node (lf 16107995340) (lf 122607492530226) (lf 16107995340) (lf 16107995340))) (node (node (lf 44532435656717) (lf 89620667007004) (lf 7231970444888118886438) (lf 44532435656717)) (node (lf 99517816152213) (lf 819754091852234792) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 981902374833176662) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 111063492853834) (lf 16577880279) (lf 16577880279))) (node (node (lf 972865490509791368) (lf 981886984287633466) (lf 9003056046445689634876) (lf 972865490509791368)) (node (lf 35738221977645) (lf 109963377033260) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890863261) (lf 122608163454988) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 7231790284410349322248) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 864770297587662864) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 13423247412) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 1004413778584485924) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 1044925280483049484) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 972880879511109644) (lf 155655)) (node (lf 24741763391493) (lf 918844284810657808) (lf 24741763391493) (lf 24741763391493)) (node (lf 119310502109321) (lf 102266795671606) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1004406082137194534) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3211625) (lf 9002758795676143108132) (lf 13490004101)) (node (lf 16174817455) (lf 1008916278163537948) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192783) (lf 117661166960726) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657395039200723024) (lf 972882535489667132) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12013756563) (lf 13423370280) (lf 7305757423382114566186) (lf 12013756563)) (node (lf 16577388723) (lf 112163608428584) (lf 16577388723) (lf 16577388723)) (node (lf 14564384969) (lf 666607518017028104) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 122610311200848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280084) (lf 131954818703472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 927853678659469356) (lf 516151) (lf 516151)) (node (lf 70925010280529) (lf 134148203995148) (lf 70925010280529) (lf 70925010280529)) (node (lf 17248821441) (lf 7969741112153366380552) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 6567779561946705330196) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 119856431841296) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 12483264570) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835899593) (lf 1044940128051331110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957921293) (lf 3449251) (lf 7969840206738331500580) (lf 24740957921293)) (node (lf 92487031319406406267060242) (lf 136349911810076) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470404365078690807826) (lf 1008918475039309900) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662515) (lf 945863686705791044) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 13423370284) (lf 9002920932959310135346) (lf 99516339626117)) (node (lf 1531963) (lf 1080977167783411752) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 74773166686216) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1004423677678944344) (lf 16846250171) (lf 16846250171))) (node (node (lf 778273) (lf 15033720928) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 1080987063388209196) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 7453331357280361742344) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 9002776801278559600660) (lf 13221666949)) (node (lf 32438613270539) (lf 85770228793372) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458688581) (lf 119859653066816) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 972882534281707562) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 1597475) (lf 1098968476817162276) (lf 9731956871)) (node (lf 64324987412501) (lf 117653515894824) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 123159932829786) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117027414004498612) (lf 122608834707526) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237129) (lf 864791194952532022) (lf 972880879511273532) (lf 1237129)) (node (lf 9224227823600260169882) (lf 819754091852234796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 105014366601228) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 846751500762972168) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 702640715028725776) (lf 1237135) (lf 1237135)) (node (lf 1026932878649893058) (lf 6863008549512073887796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 882786895388639244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3195229) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 13826064462) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 1004423675128807474) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956873) (lf 864780749122306076) (lf 7969840207837843128358) (lf 9731956873)) (node (lf 12685058197) (lf 927840484519739432) (lf 12685058197) (lf 12685058197)) (node (lf 8191327264458147414166) (lf 122605479125012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 68723839311917) (lf 1008908577555300396) (lf 68723839311917) (lf 68723839311917)) (node (lf 1008927827197264028) (lf 108858027065356) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105473) (lf 9002677715489687502856) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 9664036880) (lf 1319057) (lf 1319057)) (node (lf 127007083520135) (lf 1080973873812209716) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876133) (lf 1004418176631062564) (lf 1876133) (lf 1876133)) (node (lf 3440943) (lf 846767993437601804) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 909834881834975244) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 981894679593959440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 972888033719779464) (lf 13423263798) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 891817740720455718) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3375473) (lf 8117333094534983532580) (lf 1812045835)) (node (lf 16107700398) (lf 112160655638556) (lf 16107700398) (lf 16107700398)) (node (lf 53331750395921) (lf 123158725099616) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194345) (lf 1044940129527726140) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 123156241842216) (lf 8117414162626811232298) (lf 1220629)) (node (lf 9076653868811560468630) (lf 123158724870184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 860278797419986952) (lf 16711950553) (lf 16711950553)) (node (lf 17249018073) (lf 134155384815696) (lf 17249018073) (lf 17249018073))) (node (node (lf 121508719730843) (lf 1008918477656555596) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 1080976068271767596) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 1004393986301149204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 6936741458422261956616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 738671708118220820) (lf 2483101701)) (node (lf 100617059360903) (lf 9664692240) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 13423345728) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080992019110461640) (lf 1099000915765919782) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 7453367401470543560740) (lf 81000833945388945089052676)) (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361377491) (lf 131955220676686) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1004421477313478724) (lf 16846315699) (lf 16846315699))) (node (node (lf 10256777044238822162438) (lf 123156241842220) (lf 7305793462074738245692) (lf 10256777044238822162438)) (node (lf 103916399648939) (lf 16107044904) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 972852292678778888) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 1099000919121363032) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 516111) (lf 1597564) (lf 516111) (lf 516111)) (node (lf 680003) (lf 6862999539014284247086) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 9002857859474782650376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 801722102901522452) (lf 1006706695)) (node (lf 58827026554891) (lf 10469343260) (lf 58827026554891) (lf 58827026554891)) (node (lf 44535388872717) (lf 12885917760) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1044957720505810986) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 109960826740752) (lf 9003001990056021557284) (lf 13892706443)) (node (lf 64324987297813) (lf 136347495268392) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136355885383860) (lf 972886377539240006) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1319061) (lf 981884785264377910) (lf 7969939299124273365052) (lf 1319061)) (node (lf 35738222026781) (lf 918833285130780716) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 91265840758796) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 990866690986311688) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 918813493921382416) (lf 1826959) (lf 1826959)) (node (lf 1026932878448541828) (lf 900822192135553076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 860290893927120932) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 1098959680723648524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1044916484390387732) (lf 13356032135)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1080977173689270350) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 1099000916571226162) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 13087506460) (lf 7453367402570055188518) (lf 1543675923)) (node (lf 16443154581) (lf 1008905279020367912) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 122607492390962) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 990902975072010314) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698127515) (lf 1008911880586788928) (lf 1098987168514834502) (lf 14698127515)) (node (lf 68723570810909) (lf 12885426220) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 6375997452) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 6936714436824497684488) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813457) (lf 7084360451406527102992) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 8265069185507607035956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 990882084351082532) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 846770192460890124) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 111056043720716) (lf 1138823)) (node (lf 1026919682161262724) (lf 109960827469840) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 105014501179430) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3539313) (lf 7305712384087305895972) (lf 11476787339)) (node (lf 16107700368) (lf 113260167282716) (lf 16107700368) (lf 16107700368)) (node (lf 12396644407632502292496) (lf 8265069198701746569292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1990771) (lf 1099000917242314812) (lf 1990771) (lf 1990771))) (node (node (lf 1243022085866012676) (lf 95662008287276) (lf 1044928579018293290) (lf 1243022085866012676)) (node (lf 1581239) (lf 927853678659469352) (lf 1581239) (lf 1581239)) (node (lf 67626206978131) (lf 1004406080123928584) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 1004423677276291154) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084564) (lf 13826023502) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1080977167783411756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564942040) (lf 1004406080929234964) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 9002776794681489833992) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 6272640663966070390804) (lf 4630618117)) (node (lf 1035923583015338118) (lf 810733698323644444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1117002671636545600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 882810541734133802) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 9002893903664964468772) (lf 81000834017453136398098436)) (node (lf 8929061900174174208146) (lf 98959536521256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 8265105228598277226574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 1044942872669577284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1761431) (lf 11678277678) (lf 8117450201319434911804) (lf 1761431)) (node (lf 138001394393259) (lf 1117015860944044072) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1044940126038065160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227422780) (lf 1099000919389798492) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319063) (lf 702640709391581200) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 990873288258060308) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 8560262102494514708488) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 7305757411287486660628) (lf 4764852231)) (node (lf 102816082649227) (lf 6641611578635998052380) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980293) (lf 927853686846767180) (lf 13758980293) (lf 13758980293)) (node (lf 16108044516) (lf 1004410480989077554) (lf 16108044516) (lf 16108044516))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 8560054953404329705510) (lf 7600842263877932630150)) (node (lf 16443154611) (lf 837765192095219752) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415315) (lf 16107143280) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 1044943972181205062) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319049) (lf 109963646361658) (lf 8560262131081817030716) (lf 1319049)) (node (lf 68723570860085) (lf 1008905279020367916) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406604316) (lf 122606955347980) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056415) (lf 6124985639985762959368) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 1008885487810969616) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 105565196386356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564517) (lf 1004410480049553444) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 909817289648668684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 9003056024455457079316) (lf 1188959098322862084)) (node (lf 11745452175) (lf 900825489059872796) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 14631370842) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 891816086688284732) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 89620667662364) (lf 1044926379995037734) (lf 5570256915)) (node (lf 134702322458773) (lf 109963645501480) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549304248956297302) (lf 122608834625599) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 13872528070710259515480) (lf 1098989367538212938) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698111115) (lf 113263121031246) (lf 1044953867785797712) (lf 14698111115)) (node (lf 103916399665309) (lf 113263120072748) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843423) (lf 118760074313740) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 7969732104954111623176) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 7896017190651223769104) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 123157382692916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1044957720103157796) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1044928579017981964) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 909830483788398604) (lf 90117)) (node (lf 1466531) (lf 900825488254566416) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 8855401024664405458996) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 860285396503117862) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 3309923) (lf 747687703466000420) (lf 110510650499207)) (node (lf 131403384971407) (lf 927851484870721564) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 981902379933450326) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 122608163618876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 102265520603176) (lf 801734197529428010) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 12885426216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930391) (lf 134153237332063) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130777) (lf 118753631862864) (lf 16712130777) (lf 16712130777))) (node (node (lf 51129237020685) (lf 119860190535770) (lf 51129237020685) (lf 51129237020685)) (node (lf 105565801316508) (lf 131954818023468) (lf 105565801316508) (lf 105565801316508)) (node (lf 53332555800657) (lf 127550328922124) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018049) (lf 6936723444023752441864) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3227975) (lf 990910671452045324) (lf 1335435)) (node (lf 30239321546759) (lf 8043708236831480463376) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233317385855918146) (lf 109963646042170) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 1004421475300212774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 909820593553129611) (lf 3342709) (lf 7305757420083579682852) (lf 909820593553129611)) (node (lf 63225878470707) (lf 119857237147676) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 13691224140) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 102265520603180) (lf 9002857882564526833714) (lf 99516339626131)) (node (lf 2039989) (lf 1080976068271767592) (lf 2039989) (lf 2039989)) (node (lf 104576584825608357357895706) (lf 1004411577682149384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 14362894422) (lf 270363) (lf 270363)) (node (lf 17248559293) (lf 1015852) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 9002812823478508863496) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 6936741465019331723284) (lf 11074084997)) (node (lf 57727112224777) (lf 10469310492) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 93464864358442) (lf 2056427) (lf 2056427))) (node (node (lf 5301723143) (lf 3441023) (lf 972867685371740196) (lf 5301723143)) (node (lf 64325524299827) (lf 112155286667304) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 131955757547606) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781798452) (lf 909835982755938374) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 1008905283517022260) (lf 8117477222917199183932) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 837765192095219756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 105013292728332) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 747672307484426248) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 7600761199080276983824) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 13423198254) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990891) (lf 1098959680724262932) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 765693303332175884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8560136008302017871892) (lf 10134560903)) (node (lf 1053944578863022218) (lf 900818891990007836) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 1080976074177642572) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 810737553593761820) (lf 7305757421183091310630) (lf 10035172900632860393480)) (node (lf 134702322573477) (lf 837768490630152232) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 111057050402890) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 891820483728162884) (lf 1269787)) (node (lf 35738221977629) (lf 12214255660) (lf 35738221977629) (lf 35738221977629)) (node (lf 123160135155916) (lf 107764957872140) (lf 123160135155916) (lf 123160135155916)) (node (lf 1958111) (lf 666607517010395144) (lf 1958111) (lf 1958111))) (node (node (lf 10805813393) (lf 109960826814480) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 963880283500363828) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241445) (lf 90166329475108) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1098968476816801804) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 990895278289027084) (lf 286739)) (node (lf 88253503491431971867082756) (lf 927851484065415184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595131529) (lf 105565330604086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 882810541465698342) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490069641) (lf 3309929) (lf 6936741473815424745508) (lf 13490069641)) (node (lf 16174669969) (lf 1080973872201596956) (lf 16174669969) (lf 16174669969)) (node (lf 53331750412305) (lf 1008926176720978010) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 972880879981101116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 327715) (lf 7453331375972059414570) (lf 14161240211)) (node (lf 12282290327) (lf 113263120072744) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 1004384089891045384) (lf 16711885015) (lf 16711885015)) (node (lf 16712114409) (lf 127550328922192) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736280076) (lf 13423108220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 13690830892) (lf 516143) (lf 516143)) (node (lf 53332287299617) (lf 134155384815628) (lf 53332287299617) (lf 53332287299617)) (node (lf 1157561459784024256) (lf 8117315064743311228936) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1089541) (lf 3162443) (lf 6936714443421567451156) (lf 1089541)) (node (lf 56628540137479) (lf 123154966773776) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 8043744288718243676218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803273) (lf 1044957720237375526) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42333143965709) (lf 3539321) (lf 8117414159328276348964) (lf 42333143965709)) (node (lf 102816485367955) (lf 10469998620) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512451469747699730) (lf 117661569302606) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 945863680263340100) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 1335340) (lf 990889780731052082) (lf 810733704834072708)) (node (lf 33539064487979) (lf 14362001448) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 122604673957896) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1044957723592818776) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 565315) (lf 123153624596524) (lf 565315) (lf 565315)) (node (lf 942187) (lf 81370236452884) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 846751502105542664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 6936777493816350752788) (lf 13221798021)) (node (lf 58827831877675) (lf 810733698323677212) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 123158187999296) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1004421475568648234) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 8560262117887677497380) (lf 11745239183)) (node (lf 33538661720085) (lf 119852807585832) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 131956025983066) (lf 65426781003847) (lf 65426781003847)) (node (lf 136355885498548) (lf 945864779774967878) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 14563860617) (lf 109963377926198) (lf 990895278289190972) (lf 14563860617)) (node (lf 1548349) (lf 837768490630152236) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 90166329114636) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 882780298318807048) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 79167790317584) (lf 1564823) (lf 1564823)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 765702102982148132) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 81369229328396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 9002902902068126203924) (lf 13355835527)) (node (lf 33538124898317) (lf 810733703155580956) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 963883583377424462) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 1044932977064927282) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715081) (lf 109962102800412) (lf 8117414160427787976742) (lf 10805715081)) (node (lf 16443220149) (lf 12080021544) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571222) (lf 122606552866852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 972888583004946506) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 12886237248) (lf 990899676335702084) (lf 10537361555)) (node (lf 68723839311901) (lf 102262903357484) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510666272924) (lf 122608834625548) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067577) (lf 6125057697579801018376) (lf 8658067577) (lf 8658067577))) (node (node (lf 1581217) (lf 1008885487811002384) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 109963243388980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 972882533879054372) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 882796790993436684) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 107757508788236) (lf 1204357)) (node (lf 98967120789636) (lf 1008916277358231568) (lf 98967120789636) (lf 98967120789636)) (node (lf 1044945627757707400) (lf 113261912113206) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500754985) (lf 1004411579695415334) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3457393) (lf 8560054952304818077732) (lf 2885787659)) (node (lf 16107552912) (lf 7896125283639350624284) (lf 16107552912) (lf 16107552912)) (node (lf 62127843418129) (lf 113263388508236) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952553) (lf 1044938474623066172) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931262867980292) (lf 131954482479144) (lf 8560136020396645777450) (lf 10182836931262867980292)) (node (lf 12953510069) (lf 131954818023464) (lf 12953510069) (lf 12953510069)) (node (lf 16711885001) (lf 1004393985495842824) (lf 16711885001) (lf 16711885001)) (node (lf 16712016089) (lf 972892981051457618) (lf 16712016089) (lf 16712016089))) (node (node (lf 121506840682645) (lf 1080976071694614604) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 13825065004) (lf 1564847) (lf 1564847)) (node (lf 106390194929471083827036192) (lf 765693306889125908) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 7231889363602151653384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 7969732111551181389844) (lf 4630585349)) (node (lf 127005875364007) (lf 8265105194513416765456) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 963880284305670208) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 1004400584847409194) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 882795692287361060) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 981870488995971100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410953375891) (lf 136353267253326) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 990899676537126980) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 136350381572140) (lf 7453367414664683094076) (lf 1237139)) (node (lf 103916399648923) (lf 16643981352) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 1004421473286946824) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 1044956066809110620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 981902379597906006) (lf 778255) (lf 778255)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 972882532805312532) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 882780299124572168) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 8560090972305744085012) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 981870486713892892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140365) (lf 8043744292016778559552) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175161549) (lf 1099000916034355242) (lf 16175161549) (lf 16175161549))) (node (node (lf 11745222791) (lf 109962102702096) (lf 9003056033251550101540) (lf 11745222791)) (node (lf 12685058227) (lf 8321859624) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215052822) (lf 136354475212896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 1004421477447696454) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 1008906383028650038) (lf 8117513251714218213436) (lf 1220745)) (node (lf 68723839311931) (lf 927840484519739436) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 122606686879756) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 1044909887320064008) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 927820693310341136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 102266661453876) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1004406082002976804) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 747687700647411724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 1098959680724140052) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 900822190524940316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 1117005970708299854) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 882810542942093372) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 882796791798988838) (lf 3422724115)) (node (lf 103915996881045) (lf 1080962874132037672) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 105015306608690) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122665) (lf 1004423676739420234) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 1080969474624847936) (lf 990902974870585418) (lf 12550627475)) (node (lf 68723570745373) (lf 1008911876090232876) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 14965932044) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 7231862342004387381256) (lf 8658034801) (lf 8658034801))) (node (node (lf 15101075617) (lf 900818891184701456) (lf 15101075617) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 8855364995867386429492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 1004423674189283364) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 93463857414156) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 990902974870536204) (lf 1204359)) (node (lf 1026919682161262724) (lf 112159850332176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50033081294923) (lf 900825491073138746) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 122606687223846) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3178869) (lf 801730898994544676) (lf 13624270987)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220432) (lf 117661435084876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7852679251) (lf 891820484734795844) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836931262867980292) (lf 98966985670700) (lf 7231970451485188653106) (lf 10182836931262867980292)) (node (lf 16711688375) (lf 13690830888) (lf 16711688375) (lf 16711688375)) (node (lf 51133398278171) (lf 882810539452432392) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 963883583041880142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 14362001452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976714764448) (lf 882810540257738772) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 6936777487219280986120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 6936723450620822208532) (lf 2483200005)) (node (lf 1035927981061849222) (lf 837755296490520604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 109964048695360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 882798991828877354) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 3539325) (lf 9002902910864219226148) (lf 1171471)) (node (lf 8929061901273685835922) (lf 100059182366760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 8855401038958056620110) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 1044957722250641476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 13087653934) (lf 8560172059089269456956) (lf 12282159251)) (node (lf 138001260109995) (lf 123153624596520) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 1044909887320743944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824769596) (lf 1099005860212703327) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319055) (lf 702640709660016656) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 102266258800686) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1004423673115541524) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8560280116893024223240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3277145) (lf 7453331363877431509012) (lf 2617434119)) (node (lf 129205167055019) (lf 95667980976156) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738507) (lf 13691846732) (lf 14832738507) (lf 14832738507)) (node (lf 131957100675276) (lf 1004411580500721714) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 9002776811174164250662) (lf 1187857)) (node (lf 103915996995749) (lf 864786790262095912) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 16644014200) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 1044957722384859206) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563942537) (lf 927843788759089210) (lf 9002983988851651575868) (lf 14563942537)) (node (lf 33539064438813) (lf 1080962874132037676) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977997) (lf 105015306240012) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 6272559592575707807752) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 1080943082922639376) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 864790092823658548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 891802892548751396) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 90165322481676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 6272640672762163413028) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 105563585773596) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 15034024032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1004411581171810364) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 10939105320) (lf 8560262118987189125158) (lf 5570453523)) (node (lf 9002857884217955877012) (lf 918836583665713192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 189124053770326) (lf 122609103093823) (lf 189124053770326) (lf 189124053770326)) (node (lf 13872528070710259417176) (lf 1099000918181838922) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14698373275) (lf 1638563) (lf 1098999263142838352) (lf 14698373275)) (node (lf 106115557138589) (lf 1638444) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827035) (lf 118753631862796) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8117306057544056471560) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 8264952072126085890064) (lf 417827) (lf 417827)) (node (lf 119310502125765) (lf 131953475846196) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 1098968476817285156) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 846774590507466764) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 103359462211596) (lf 155653)) (node (lf 1351717) (lf 105562780467216) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 8855446060660679245876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1004400584578973734) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3342691) (lf 7969741127546529169444) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 13423050780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1008923977697722454) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323209296) (lf 945859282216828988) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 105564055535656) (lf 9002812842170206535722) (lf 12013723795)) (node (lf 12282388647) (lf 1008911876090232872) (lf 12282388647) (lf 12282388647)) (node (lf 15101272279) (lf 74773166129160) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 122610042732624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 123158725419104) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 136352864600108) (lf 532543) (lf 532543)) (node (lf 70925010313297) (lf 127558314950668) (lf 70925010313297) (lf 70925010313297)) (node (lf 17248952545) (lf 7231871349203642138632) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1044956066809085964) (lf 1597579)) (node (lf 56628540153895) (lf 8265069165716397735952) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 119859250413626) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 990896932522786854) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740152582155) (lf 3252619) (lf 7453331372673524531236) (lf 24740152582155)) (node (lf 92487031301390908245950482) (lf 123155772080156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618214931) (lf 8265105227498765598796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 107758515519556) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 105564055535660) (lf 9002893911361545863218) (lf 10537312389)) (node (lf 2040001) (lf 13825065000) (lf 2040001) (lf 2040001)) (node (lf 121510733439179) (lf 909801897895477256) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 990910678095855704) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 14631067738) (lf 270359) (lf 270359)) (node (lf 1581217) (lf 1008926169741606956) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 909832138022010900) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 7231970428395444469768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 765693305882492948) (lf 13221568645)) (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 113262583201856) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925323) (lf 122606955659306) (lf 1925323) (lf 1925323))) (node (node (lf 5301985295) (lf 3506559) (lf 990882084149657636) (lf 5301985295)) (node (lf 29140480991253) (lf 113254932512808) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 136353804124246) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250566708) (lf 1004413780866187334) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10134659209) (lf 98966986260532) (lf 8560199080687033729084) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 109962840096812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 81370235961356) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 765686706262343688) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 85771570872336) (lf 1564827) (lf 1564827)) (node (lf 11953940561512599404548) (lf 119858445107246) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 801722100888010764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 98966515908636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806791) (lf 1117004871196672076) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 972882534818578482) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728588) (lf 819744752848519196) (lf 846767994779959334) (lf 10035389081661512728588)) (node (lf 134702322573461) (lf 864790088797028392) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 9150593984532266614870) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 122609103142986) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 102265521143866) (lf 909834882237677636) (lf 3959660571)) (node (lf 68723839311925) (lf 109963645501484) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008927827197264028) (lf 107758515421196) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958079) (lf 8117233999950018412552) (lf 1958079) (lf 1958079))) (node (node (lf 12953329821) (lf 918813493921415184) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 981894682009878580) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007269) (lf 122606553006116) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 765703198936973324) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1044938474622779404) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 13422952464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 864791192335286326) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 882796792805621798) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3342697) (lf 765702101975515172) (lf 900799099506311300)) (node (lf 16174817425) (lf 1117002669220626460) (lf 16174817425) (lf 16174817425)) (node (lf 62127843434513) (lf 1080987069293920352) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194345) (lf 1004421476776607804) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 1335336) (lf 846770193803214890) (lf 14161436819)) (node (lf 16577388711) (lf 1638440) (lf 16577388711) (lf 16577388711)) (node (lf 136904298930377) (lf 738665112055087112) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114393) (lf 127558314950736) (lf 16712114393) (lf 16712114393))) (node (node (lf 103914386186389) (lf 13690830883) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 963882476215304236) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537232) (lf 1004392886789505044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 9002758780282980319240) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3195211) (lf 7231862348601457147924) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 131951059927056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 918844288031883328) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 1098983323579875366) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217707533) (lf 3187075) (lf 8560136017098110894116) (lf 42334217707533)) (node (lf 133603213615283) (lf 8043744272225569259548) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668770955282) (lf 119860592590926) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 1597484) (lf 1098976173398556722) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 14630469672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1004418174752014344) (lf 121510733373595) (lf 121510733373595)) (node (lf 1130536563082215610) (lf 1098997069152944216) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 221199) (lf 16107724912) (lf 221199) (lf 221199)) (node (lf 581699) (lf 136347764326444) (lf 581699) (lf 581699)) (node (lf 942115) (lf 122605479264276) (lf 942115) (lf 942115)) (node (lf 3260685) (lf 8117414143935113560072) (lf 3260685) (lf 3260685)))) (node (node (node (lf 882795696851320965) (lf 3293523) (lf 7231925398996240449556) (lf 882795696851320965)) (node (lf 32438747488267) (lf 864776894657429532) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458688525) (lf 131954281152576) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 1004423674591936554) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 89619861667856) (lf 9002983975657512042532) (lf 13892722831)) (node (lf 64325524299813) (lf 123151745122344) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 136354072559706) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027414004498612) (lf 1004418178912763974) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1777815) (lf 109964250497078) (lf 1044938474622943292) (lf 1777815)) (node (lf 35738222026805) (lf 864790088797028396) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 122606552645644) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 909801896485683208) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 810727101253877776) (lf 1826967) (lf 1826967)) (node (lf 8412634141899923931268) (lf 900819993112264756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 972858889278226444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 33538124849165) (lf 6863008536317934354460) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 981897981886939214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 927831143905607708) (lf 8560136018197622521894) (lf 87970662170760)) (node (lf 12148056213) (lf 963869282075574312) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061472918) (lf 122606687084582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 972888576562495562) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 13087801408) (lf 1044942872669454404) (lf 10537361547)) (node (lf 33538661785629) (lf 109964048203820) (lf 33538661785629) (lf 33538661785629)) (node (lf 123160135041180) (lf 111057050353676) (lf 123160135041180) (lf 123160135041180)) (node (lf 8658067569) (lf 6272631650169745866760) (lf 8658067569) (lf 8658067569))) (node (node (lf 1843361) (lf 79173159059472) (lf 1843361) (lf 1843361)) (node (lf 118211393151111) (lf 112162266251316) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 972867685841567780) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 1044926379994693644) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 990899676335603724) (lf 1335429)) (node (lf 125356406513826) (lf 1080973871396290576) (lf 125356406513826) (lf 125356406513826)) (node (lf 1044953874296258696) (lf 117659958689846) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 909832139229970470) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033271307) (lf 3482023) (lf 6936777502612443775012) (lf 5033271307)) (node (lf 131954281660560) (lf 8043699236229295472668) (lf 131954281660560) (lf 131954281660560)) (node (lf 62128917192721) (lf 7896134317226884448332) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974505) (lf 1044957721713770556) (lf 1974505) (lf 1974505))) (node (node (lf 1243008891726479364) (lf 136350381572136) (lf 9002857878166480322602) (lf 1243008891726479364)) (node (lf 1499317) (lf 136352864600104) (lf 1499317) (lf 1499317)) (node (lf 1117015867454570696) (lf 1004396184519131144) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445854497302812360920) (lf 1004421478253002834) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121508719730837) (lf 13825064995) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 963883575726948396) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 1004396185324437524) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 765686708812726280) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 819750800901554310) (lf 8855401004873196158992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 981894682815184960) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465800) (lf 860290894329774122) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 7748515306650433257508) (lf 81000834017453136398098442)) (node (lf 8929061901273753084066) (lf 1008892086760243228) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605092909203) (lf 13825441870) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 1004423676336767044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 10939760684) (lf 882808886426894396) (lf 1237127)) (node (lf 138001394393267) (lf 1015848) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 990866691188293640) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619388) (lf 1044957723861254236) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86441664369572614215221262) (lf 1008926174237950042) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 900818893197967406) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 972858889748545556) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1044909887320621064) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 9002812830075578630164) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1008892084880769052) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 8265105220901695832128) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112397) (lf 1004406082942500914) (lf 16175112397) (lf 16175112397))) (node (node (lf 13892706439) (lf 109964250185744) (lf 6567806593440074252326) (lf 13892706439)) (node (lf 12148170917) (lf 810743593928343592) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038389123694614) (lf 15033401440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 990900776048754758) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 100066497888310) (lf 8560235109484052758588) (lf 14563844233)) (node (lf 33539064504365) (lf 12080021548) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 105014769303564) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 1098953083653816328) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 9664004112) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 837768495059386420) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 882810541331480612) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 846766893925957644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8117540251321749930004) (lf 1122313)) (node (lf 11142328850567594819598) (lf 102265050841116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 113263120449614) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194287) (lf 882808887433527356) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 1008895937198424092) (lf 9002893904764476096550) (lf 5570207763)) (node (lf 134702859460773) (lf 98964368425000) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956297302) (lf 105015977697340) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077785) (lf 1044946171204460618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 105564056027200) (lf 1044946171204337738) (lf 14698111123)) (node (lf 106115557187765) (lf 105561438289964) (lf 106115557187765) (lf 106115557187765)) (node (lf 778327) (lf 115455096930316) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 7453223270889304653832) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 7600869285471334072336) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 117659824472116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 1044940127917113380) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 972870983906312204) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 120952453726220) (lf 1335431)) (node (lf 1368103) (lf 7896125277042280857616) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 105565599039546) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 945860936248999974) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3195253) (lf 8560090981101837107236) (lf 11476885643)) (node (lf 32439284441139) (lf 8043708243428550230044) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716473473078771728) (lf 119860458373196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243022086335799300) (lf 98960543219756) (lf 846774591849726002) (lf 1243022086335799300)) (node (lf 2039991) (lf 963882476215304232) (lf 2039991) (lf 2039991)) (node (lf 67626206978123) (lf 882780300131205128) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 1044957723190165586) (lf 8255332443) (lf 8255332443))) (node (node (lf 990895282853224602) (lf 1008919577168183374) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1441222253865320480) (lf 14630469676) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9445746397716005191840) (lf 882786897200971796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326211) (lf 7231925392399170682888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 7231871355800711905300) (lf 4630683653)) (node (lf 22542605918217) (lf 864776894657396764) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 7600977398250670227520) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 1004410480452206634) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3359103) (lf 909817290051633188) (lf 3154255887)) (node (lf 1482805) (lf 102258474057768) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 8265123242996786741326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 1098986074036666436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 837768497676632116) (lf 9002893916859104002108) (lf 14429642899)) (node (lf 138001260109979) (lf 1117024657037197352) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 1044957718224109576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 1099005867393450088) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 6641530507245635469328) (lf 1564833) (lf 1564833)) (node (lf 1459221259950268482) (lf 105564793733166) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1990887) (lf 1044916484390510612) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 9003056017858387312648) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3293529) (lf 846758099175309332) (lf 4764917767)) (node (lf 837765199679471754) (lf 6715425576528734748700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738501) (lf 963882483865796684) (lf 14832738501) (lf 14832738501)) (node (lf 16108044492) (lf 1004413779524010034) (lf 16108044492) (lf 16108044492))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 6936777503711955402790) (lf 44531361898509)) (node (lf 103915996995733) (lf 109962840096808) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 8265123247394833252438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 1098987168514957382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777825) (lf 12483584058) (lf 8560280145480326545468) (lf 1777825)) (node (lf 68723570860077) (lf 98964368425004) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 122607492284428) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 6567707497755597504520) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 1116971880478474256) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 918844287226576948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908965) (lf 1004411579561197604) (lf 1908965) (lf 1908965)) (node (lf 3309863) (lf 972867685371379724) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972292462395396) (lf 3539297) (lf 6567788577942053109796) (lf 1188972292462395396)) (node (lf 11745419407) (lf 8265006121918684200988) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 16107765872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 909830485197799484) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 4496654376) (lf 8560280133385698639910) (lf 10134659219)) (node (lf 1499191) (lf 12482723880) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 111063492976714) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554793) (lf 115455096930384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 1638595) (lf 1099005860212703312) (lf 8043618171440365453450)) (node (lf 864795044787683484) (lf 117661166649388) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827031) (lf 122610042732556) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 9002749773083725561864) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351843) (lf 8855247882485865283600) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 136351522422836) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1099000915631702052) (lf 16040927463) (lf 16040927463)) (node (lf 3473723) (lf 1098976173398310924) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 945859281344233484) (lf 90119)) (node (lf 29140078370853) (lf 8265006115321614434320) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 7084387493895012302902) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 860290894061338662) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907717) (lf 3178857) (lf 8117315080136474017828) (lf 9731907717)) (node (lf 12953444497) (lf 981894680399265820) (lf 12953444497) (lf 12953444497)) (node (lf 44535523155985) (lf 1080981571735781462) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657395039200723048) (lf 1004418178241675324) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161207443) (lf 13423108136) (lf 7231970447087142141994) (lf 14161207443)) (node (lf 12282388631) (lf 105561438289960) (lf 12282388631) (lf 12282388631)) (node (lf 136903762043081) (lf 122604673400840) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018101) (lf 120952655151184) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569869) (lf 123158725681248) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 13422788652) (lf 516155) (lf 516155)) (node (lf 53332555735073) (lf 134153237331980) (lf 53332555735073) (lf 53332555735073)) (node (lf 17248952513) (lf 747672310303211528) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3293511) (lf 6125057704176870785044) (lf 1597587)) (node (lf 30239724199943) (lf 117657408552976) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 123157785346106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 1004423674323501094) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957888523) (lf 3424633) (lf 846766895268331556) (lf 24740957888523)) (node (lf 92487031319405306755432466) (lf 131951865233436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668972421186) (lf 8265123241897275113548) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662547) (lf 122608700489796) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 13423108140) (lf 9002902918560800620594) (lf 12147990677)) (node (lf 136352328237236) (lf 1008919572671741992) (lf 136352328237236) (lf 136352328237236)) (node (lf 138003542139091) (lf 1004413776705437704) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 990910671653404760) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 2105537) (lf 119855089664044) (lf 2105537) (lf 2105537)) (node (lf 876647) (lf 909808494965243924) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 7305757404690416893960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 8560054943508725055508) (lf 11074183301)) (node (lf 32438747504683) (lf 1080949679992406044) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 117660629778496) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925291) (lf 1004418177033715754) (lf 1925291) (lf 1925291))) (node (node (lf 9731956875) (lf 3539327) (lf 1044925280483409956) (lf 9731956875)) (node (lf 64324987412517) (lf 360488) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 14362312790) (lf 65426915254343) (lf 65426915254343)) (node (lf 136355885498596) (lf 108858027147334) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237141) (lf 837769597188259894) (lf 945859281344397372) (lf 1237141)) (node (lf 9224227824150619963546) (lf 11677319212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 122605478772748) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 801715503818178568) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 8264843985735028801552) (lf 1826971) (lf 1826971)) (node (lf 112713432342661) (lf 11677958190) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 860278799299035172) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 846758097832804364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 8560172037099036901396) (lf 13355786375)) (node (lf 33538124898341) (lf 8264952078723155656732) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 112163608821836) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1004421476105519154) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728584) (lf 837759151358033948) (lf 7748479278952925855782) (lf 10035389081661512728584)) (node (lf 12685058213) (lf 109963242799144) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061571270) (lf 122604673818632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 109964049014848) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 35738221912093) (lf 12482723884) (lf 35738221912093) (lf 35738221912093)) (node (lf 123160135155868) (lf 122608700391436) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 8559955857719852957704) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813469) (lf 927820693310373904) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 1008916279774150708) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876165) (lf 945846088077295652) (lf 1876165) (lf 1876165)) (node (lf 3408175) (lf 801731996492808204) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1098981670956531724) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 963880281084444688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044953874296258756) (lf 918844287360794678) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3285391) (lf 7969759141945038684196) (lf 1138699)) (node (lf 12886327440) (lf 109961632776220) (lf 12886327440) (lf 12886327440)) (node (lf 62128917192781) (lf 1117015866312949856) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974511) (lf 1004423675799896124) (lf 1974511) (lf 1974511))) (node (node (lf 7748434236364146507923) (lf 119857706909736) (lf 7969840210036866383914) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 119860189937704) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 1004392885984198664) (lf 15101272265) (lf 15101272265)) (node (lf 17249018089) (lf 134148203995216) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 13691805772) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1008918473160097836) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 860278798225293332) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 6567806576947399835656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 136349106503696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 927851487286640704) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 1098969576328912934) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 3219847) (lf 9002857874867945439268) (lf 42334217805837)) (node (lf 102816619585683) (lf 8265105201110486532124) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222074355730) (lf 123159127523406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 972885278027612228) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 119857706909740) (lf 9003056040948131495986) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 15033172008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139035) (lf 972882532000006152) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084829) (lf 1098997064119607384) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 778263) (lf 16644595832) (lf 778263) (lf 778263)) (node (lf 614467) (lf 6715425586424339398702) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 945837291984273428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 8560136001704948105224) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3342675) (lf 7305712375291212873748) (lf 1105927)) (node (lf 58827831894059) (lf 109961632120860) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132727140421) (lf 136352327729216) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250155) (lf 1044928579018416170) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 8560280132286187012132) (lf 11745222795)) (node (lf 64325524299797) (lf 131948911886376) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 14630748250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706416615604) (lf 972886383981690950) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10805747849) (lf 13087719478) (lf 1098981670956695612) (lf 10805747849)) (node (lf 35738222026797) (lf 109963242799148) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057741) (lf 105014500835340) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 74772159496200) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 109960826781712) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 100067638165556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1004400584444756004) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1044916484389896204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 990873288056635412) (lf 13355901063)) (node (lf 1351112876580175884) (lf 100066027552796) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 100949364644900102929432590) (lf 1008919579651211342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 1098983324385181746) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 10940022812) (lf 9002857875967457067046) (lf 1204243)) (node (lf 16443154597) (lf 981883680853491752) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 105014769737770) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 1004421477716131914) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 981890282822516800) (lf 9003056050843736145988) (lf 12550643867)) (node (lf 68723570810925) (lf 927847081589604396) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 122609103093772) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 6567779555349635563528) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329809) (lf 95667175669776) (lf 12953329809) (lf 12953329809)) (node (lf 127007486173319) (lf 113261777895476) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 1004421475165995044) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 1098969576328445964) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1044942872669356044) (lf 1597573)) (node (lf 125355399856260) (lf 1117002668415320080) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296242312) (lf 119858981978166) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282196226605860044900) (lf 1004413778718703654) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033517067) (lf 3506545) (lf 7231925407792333471780) (lf 5033517067)) (node (lf 131954281660560) (lf 8265060165114212745244) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716473473078771788) (lf 8043708269816829296716) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2105585) (lf 1098981670956818492) (lf 2105585) (lf 2105585))) (node (node (lf 1243022086335799314) (lf 10939760680) (lf 990885382684540970) (lf 1243022086335799314)) (node (lf 16711606453) (lf 13422788648) (lf 16711606453) (lf 16711606453)) (node (lf 51133398278219) (lf 1004400582565707784) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 990907373118521426) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413228692) (lf 13825761358) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441222253865320508) (lf 1008919572671741996) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 123709890961569) (lf 1004400583371014164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3285391) (lf 8560054936911655288840) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 9002749779680795328532) (lf 2483134469)) (node (lf 1035927981531652258) (lf 85764860084252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478226456770) (lf 1008916280579457088) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621449416) (lf 1004406082405629994) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 8560172045895129923620) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 95660598984744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 8043744299713359953998) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 1044942878508122180) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 109964250431534) (lf 7969876248729490063420) (lf 1499287)) (node (lf 103916399583387) (lf 1080987063388209192) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1004423672310235144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 1098999263142862940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 123156242071648) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1004421474092253204) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 1098953083654373384) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 7231970434992514236436) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 85770228826140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1008911877969543232) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957100675276) (lf 882810542271004722) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 13892968591) (lf 10939924496) (lf 6936741474914936373286) (lf 13892968591)) (node (lf 12148170901) (lf 819750793317302312) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748167) (lf 136355548954736) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 1004423676470984774) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777813) (lf 864793393975787578) (lf 8117540273311982485564) (lf 1777813)) (node (lf 33539064504349) (lf 981883680853491756) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861196) (lf 93464864047116) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056431) (lf 6051198663690790535176) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 963849490866176016) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 900825490670485556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 882795693293994020) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 882795691481792524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 9002983966861419020308) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 837755300919853084) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 14362935382) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 1004410481660166204) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 1080953531236483100) (lf 972868784883367974) (lf 5570224147)) (node (lf 134702859460757) (lf 109963377033256) (lf 134702859460757) (lf 134702859460757)) (node (lf 189122443157590) (lf 107764958093380) (lf 189122443157590) (lf 189122443157590)) (node (lf 70926621024345) (lf 1044957722653294666) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627467) (lf 112163609141324) (lf 1098989367538090058) (lf 12550627467)) (node (lf 106115557187741) (lf 112163608428588) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 122609640030220) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 738665111048454152) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 119858847760436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1044925280483532836) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 990885382684229644) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 127550328799244) (lf 1597575)) (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 864793391358541882) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 1004418176765280294) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3277173) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 30240126951443) (lf 8265069172313467502620) (lf 30240126951443) (lf 30240126951443)) (node (lf 12396716473473078755344) (lf 123158993305676) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8255332435) (lf 909834889686761540) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312403) (lf 100066497314860) (lf 7969840214434912895026) (lf 10537312403)) (node (lf 1581237) (lf 981896874993221672) (lf 1581237) (lf 1581237)) (node (lf 104575551798932480008470554) (lf 1004410478170505224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255266907) (lf 1098993770618060882) (lf 8255266907) (lf 8255266907))) (node (node (lf 990895282651873428) (lf 1008919579315667022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581245) (lf 15033172012) (lf 1581245) (lf 1581245)) (node (lf 1153045214564941984) (lf 1004410478975811604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 801715505831755784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 747678907372978196) (lf 4630814725)) (node (lf 57727112241189) (lf 109961632088092) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 112163071557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1004411579963850794) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3383707) (lf 8560199067492894195748) (lf 5301739535)) (node (lf 33538661834789) (lf 105557411594280) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 119861129461846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1098986069003329604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 109964250480692) (lf 8117459208518689669180) (lf 12282159239)) (node (lf 138001260044443) (lf 810743593928343596) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 666607512983797768) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 7084252365015470014480) (lf 1826977) (lf 1826977)) (node (lf 1459208065340948484) (lf 864786794288775214) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1892547) (lf 1044957719029415956) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 738671705165299724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 7969840197942238478356) (lf 4765048839)) (node (lf 1053944579064422562) (lf 6862999529118679597084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960038027460) (lf 981896882375311436) (lf 120960038027460) (lf 120960038027460)) (node (lf 15705342156) (lf 97862910869554) (lf 15705342156) (lf 15705342156))) (node (node (lf 44531361882121) (lf 89620666974236) (lf 9002812839971183280166) (lf 44531361882121)) (node (lf 134702859460787) (lf 918829986595848232) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441649815) (lf 9150566962934502342742) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 1777801) (lf 13087752250) (lf 9003002003250161090620) (lf 1777801)) (node (lf 68723570860061) (lf 837769590141796396) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733389981) (lf 105015977410572) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 6936642379230459625480) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 810727101253910544) (lf 6510092321) (lf 6510092321)) (node (lf 118211393167559) (lf 927851486481334324) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 909817291058266148) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 990882084149297164) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292932182020) (lf 3162467) (lf 6936723459416915230756) (lf 1188972292932182020)) (node (lf 16040452263) (lf 864776898684125212) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 16644636792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1004413780195098684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 98966985670696) (lf 9003056034351061729318) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 109964048203816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 189124053827673) (lf 122610311200831) (lf 189124053827673) (lf 189124053827673)) (node (lf 16712130805) (lf 122609640030288) (lf 16712130805) (lf 16712130805))) (node (node (lf 1286173) (lf 117661166649379) (lf 1286173) (lf 1286173)) (node (lf 105565801365684) (lf 119860189937708) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827023) (lf 122610311200780) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 6272640657369000624136) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 810727106085814288) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 12080611380) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 860280998456541222) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 882808885621522444) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xade10182b6897f0ee425f44b9877212e211ac1ff04690fde1da83f689df15f427744ed8afa13b2275c57d09d50aee10182ba856b080c15a42b984060ae2132c20104c90fe61da83f887eb0ed41fa43f1876a0fc21f9c3b507e510ee1db843a887b0edc21e44bd877212f2273c57d09cd13a62be84e88b3b15e42ce519f8ce6467a29fc57b0a7d14ee2bd853a8a7315ec29c453d8af614f28c5c3b72315166e2bc859a8b3315e42cc459f8af2167a947c3b5251d49de2849276a4d70ee493552538402494a17cc5ed05f1490e0fe9242a3ab15f48ea41a184060682951c049235908e63068238a54300f41e1529fa46a0f0a94ec0f524f11ef643787bd02314a6e3fb885390f6214a3fac8a90fe946ee8dd82a4a53305bc0cb4219846a08dc00785b104314a5e0a98157082d4a5636083c310362282949c0f324f14a4613c809904c146ce2f391b2a51f01c430683f8a51b034c067802887870eac1e1528b8ae21df42c744bb877212ea93bc13924ed4a260fe86032362003c11d528783ae0d440c4c16503114a160bc80c703a51f1e40887c6a4eb077c93a45938ae2164a1e7c045079d4a0e30186328cdf19c433785cc914f22a4453527f9f5e3d4c0c08f669ecb49fc7b28185030e3cfa7b2cf6503023d42940c6030c5d49fe7af8f4903063eb293ec27704bd48ce2f79232a4f71fbc4095279875600f408c9235078512ee35984baa4ef15f437283e509d912ee08684baa4eb15c43be858f240646621a2c38f06893d667c18f5903023d0a1e8c04b07a149ce08184bca4e349a4936526f857600a412c8177068d49b6032823aa4d715ec2be84b6a4d3182c3038766854b07ec15252678772040c25d5265877212ea931c5e9042d49862fb805724bf186c92ec07d24b7222c3d2c86f0f4949660ff8603046d495e05e8274868f0e3c1a3525582de0672929c6510142098a927c76b0d7a1cda3d4c7a9249d49462e9861a89f7130c27d524f83f2024c12a45a18f0a1682540ca09150202a45bb524d8ba60f0a8b3c45308a2111c8b347a98fbe1ea2925c13909d549261c786a50d520d22419c3af0c7e20cc9225247836e07040b0524583f2025c12a481b90de206a921c5ef00960862920c5ed0d9148fe07a803b05a2475c91ed1cf023148ee43787bca47317943645237875611540c191db23f248d640e87bf90061efa919c04b042d48c62dd85bd0e59468630691a088fb15e4066847ca45f1e242cf522d8cce0e2c05e827287371dbc1c281df06d20e6a1ccc7710731487e2b88779092a164217cc1fd05f2487a915c7df0f9d48a634e80f302320a94913c7ef0f7148961da857f0afa0fe290ec78924391c3e380870f0ecd488e04b82528fdf22b43f7522183fa0bb490fc047043148762bc81f30b41486e0f49219819a03b290bc10d097d0c061c48300878300cc1e08079242b1e8440a51ff870a47fa909c033078148461da806b01ae0fe2881c1f903f6440a11cc1ff00e209fc11c520f860a4682906c8050fcb22fc3f2520b837a073c076489190e61f0e45a87c2906f224441b520983fe08e28d0c1ff234147062bf80d72381481e322865aa40b15c40ef91ff0b22480e406887990f621e2900c38923ff077c1ce51fd871e1ca43378766a3f715ec1c7872b0ecd0686359810d056d067e0cf81b7034147e616491f781e6046a8fac5d5041d47ce2fd805f07b947c60f480eca3df01ec8f6c7d10f4322bc3d051eb80ae01f28f4c8130785479e121807aa3cb090c10651e38f1e204a8f0c33703a5477e2dc85b304c11e5e3cb889f0d8520ae41588ad1025477600c80110119053e41588ad0f9d00960128011079d05160a7814503a5476e2eb803d07891a4e349868d0ecd476607a811aa3af17641688210a3ab1ba40a184eaa3a707640da858f0f9222fc43851d18236473e3ea87bb911e1eea8e6c6fd0e0a1d9a8e5c5e3042947262bc85a08f370edc3cd51c7828e074a3cdc651014210ea3c9c5d10f421e943c9879b113a222c36085a90c35471617382ef20c90b6e17a82db20a9470e1d98407079d03fe394834281fb03fc07e81d2a3771fbc456889a8fb746ec3ed51c18cfa11f21e5c3b30795463e10182e5231d46fe2bf847c904f21bc4134891917e22428dec8ad1055207e1d983d08f1f1e3c40f51bb915a221a8d6c3b323591f7e45687dea373208441651b78272074a425c797109546d62fb83daa36711741e848898f262222410c7931041084e0fe82ed042546c62f18216a35f0ecc1e74833884e20cc3f051ad8bd60f428d5c1fd042546a6080812a90671e6c419421783fa085a8d3c8ad0fb5086e0fe821aa34b17e430d47b3820604aa330c8770cbb22543d94141827a0504014413f8cc216cc32e413b827e04ec0144135826a04cc01451a3817a039a8d0c0710475467e2bd842d08f906c60d881ad0e360cbc8cec73923371fe445f88b0a3330e141cd5197813209e4132519585ae040415b46d18152038a365c6d10b6a1b2a8c9c355183946465178a2b09e6289a8c7c1010d520ada8c6c1b9038206728c5c16d02e210f28c4c1bb03860672106c1f50419461e3a9874b02de0d128c2cc61092a28228c1cc8d092228528c0c48f090a31ba8bfc06900da074a1dfc3ab077d3efe8bf9181005a00c47df5181a2fe3d5c01b8f3ea2ff00bc01a803b1e81) (ReplayFast.packedGroup 6 0x67404180eca6d3079c99440838082020c9a45367819a19cc1ef847ea6870e3c9a140638082018c0145365808a0f2a9b1c36726a94d8632891bea6bf14b40e947c38f86062a9aec50f24394d6e2f68214a3bf46ac10a801123bd3ed61ef840e9f0f3ed47bb823f1f0d4d662ef86cca6af079c2b09328a6ab46640c593538f8a20329a8c0bf01c94d3e3408296a69b4c641e1524d8cca02fc926534b827213ba356c6ad0dd54cae0b2932aa69305ac0b68028a6570d7c99548638d4e499a41cc86310714d1e2f586cca63f1dc41b4931ea68b1b843b3446d883619b423653438e4a0d149a0c6ad0ecd4cfe3368272a67b079492a533b808e086a99cc61b11121f4299bc80d10f2164a99ac039016d4cce1b58398a6631d74142532f8aa61dbc2c8532d82ca4cae38d832ea6531e142cf53278c8e097a992c5eb235d46de2be91b6a6471dc49405321913e201a98fc1db015a4c42985c12526154c7642884d2a5ab077c96a52cba5961a2298dc20f26331f6440e53178e42106c29148918aa6224290fc72b0a7d22460ec84950152487c4488877035a197407253158db204bc2695313892a4b52988d1990fc60392158c72502e60ac41a4530f8f8e22ea986c1690e420cba985c11f00514c260ca8160a60f06ec0e48160a60b019490453038f0a4ab2940d1992502201a980c5e707914bfe3f19198a5fb05c429e52fb8c1a0fda97cc16f06fd4bde0e180eca5eb1c6429152f38a1e166a45cc80311714bc604580eca5df07b42cf489183b22242976c42d23814bae1e9841083631c6c39c81b111621f9413952e982f61cac29e52e787be11ea972c75d09d94b8e0eb92e18ef6466296fc55d0b3d1f8e3da880c84df466413787e310154b763be9198a5b7470414952d98086086a448d21f1122062a96bc11102c14b563be919924061642969c0cd233d4b464078898a59f1e3440952cd83e2167a965d2c50b254b2638c8738a58f17a410a52c590f2225a961c39f07054b063368274a57f180c93652bd81ce1ede3db868aa577212c40c52b98cca1a1295bc44b21654ad644f8884a567227c43952b1a43e4abe33080e6a55b143c955c1ed23914aa640d87c8a54f21fc43852858b1e21cc940c89f0e7149f604c80a1237d018e030806303a549c63cc87c8a4df17743175257836a220a926c0e50d121ede3db8898a47f19cc23f52378bae4a52917c5dd250148a61ef84eca44702fc0735213808646aa902c03d2529480608686b3057147e6007801b025547d644f873aa3d3080c93751d78bae47a28e9c57123a546d60ff9270a34707ec91443c187560f02463c38524091b460ea86d0918b15ec94248c380664932419c097106523060ff927c917f0e2c92b48bd8af248ba1ccc385073122d60fa923e91670eac90948af807a48da456c63f244522a61d691b4914b00ec8eb489583ea47d243dc77d240121be01e91f885b70bcc16d420b83ea082a1cec385073909ce1c5827284ab07e412a425783f2095a129c1f904a510ae1d7842a90cb076c8d145918ae216421ebc3ad07ad0f761d683dc86070e24181422f83ee08ba116c1f7045909d61c58274884f0ebc21342ff87120bfa107c1f5041d08460fa8210855307ec15442a783f60a9a1cbc385072d204601e83be877b0eac1de43c587560f12255c3b109550f661d683d887b70eb41ed44a78762129a257c3b1095d12a61d884a88a3f15cc28f45238ae6148a236c57708d9203e408880e9003204440047ed90221fb23dbc8110f6d06d643d81b48f8b21ec3e2480390f621923dac87b0f690036401800c8fb3200c3ec47b190061ec23d3c8030f4d1e66437879890bb21bc42e484390de210a3d7c86f0f5d2136437884c9127225444947eb912a1faa3f1c8950fc521464548850913f22d44594863916a218a3fdc8b50ff521fe45f887e8f3b22fc3ce4861917e21823fcc8bf0ff11fce45f87f2911f223c44f486d911e21b242dc88f10b521ae452886a907f229441f482f914a20ba3d5c8a50f55215e4578856907b22bc41e47cd915a1f323c6c8ad0f19211645688448e93231c3a4488591821d22441c8c50e912206461874890ff22f43a445af910216ba3e6c87f0b5d1f2e44285ae8f93220c2d741b58f9a06d23e0c7cb03691e763e481b482631f04098400d8f3a00323ccc79900191e563ca800c8f231e44006478d8f1a0032952c049103d0cb61c3832c865f0e1c19745218ae61482267c575099d13462ba84d089ab15d426a44d38aea134a237c57708dd10961d7842488530ebc2144423875e108a256c3b10959163e2b8858e8b1b15c42c6529184024a428d9c3b323654a2e0ef928a879f0ecc1e745a18af21682936c1ff24d90f461d983d0a49715f49255273877249ca907c60d241d487e0ee921ea3ff1df48ff52458c7e491290bc6b3242d476e1d591daa39707f48e551f3875a47ca8e1c5e1238503fe1c780fe8427011c109428587260a1210ac1fd042912062bf848084bb080412e42618402098212fc20104bd0f361d983cc8a6f15ec29b43c987660f2221fc3b7087d10e61db8438886f0edc21b51958406465223dc57f08f511e62bf847888ff15fc23f431187220c4225bc3b9096d0d261c7834886870e3c1a14341871e0d0211dc1ff047508de0ff823684c7080413151978402465a159c2030565)) (q (ReplayFast.packedGroup 6 0x504e1c9838d051d3896a098e25286a113c70c5413a82a371c3de82bd282650e470585db007e08443eb881b078a50e47058e1908a2353aa1cce031b1e50de02491b2a86b504ca0a8dc70f7a0af4a19c5db007e0844a18c7d710360f12a15c5e1254938b62fb83d69c43019c1fb4e0788160f3a701ce03282a371c01d87bd057a3884712923d1c0d30a61a8836b1851381ea0994151b8e00ec0fa87bd057a084445285cf0bb617547168e0b1c52381c22e941ca8275054a198dc69c4350546e381f51c4238b4a0994331149504ea0a8dc71c0600ec3de82bd28561f5a710ce03282a371c01d87bd057a3884a098e0b247a381ea0a8dc7007604440e581bd1c0e1754714870b0d2a058420386349c0f50546e387bd057a381aa09d4151b8e00ec3de82bd0bb650c43eb8e078422504c1758e069c4350546e3803b0f7a0af47108e0b0bb650c43eb8211286750446ff82691a9d50c6a0a8dc71c0600ec3de82bd285748eca154e218bd615040888753037a07149ef8e210b3a38642c18d4f0332060c552542ba856046aa17c5250ac550b637a86c0a85705fc1c7838d030a0e047035429880e0f2270ec6a70d8d380e07a80f31c3a5084701542780760462a12c4070bc20f22a11c2bd023150861c78391283f043435982baa83b102ca0dc045079950661c9838d282f1a5414851c38092470aa09d4151b8e099ca0954158f7a0b9c17782d505da381c7168e031b1e353ca0a92331c1550560c0869d01e61ef415e886f0f721fbc153832b282737fca08c38f07264c9aa07c6a905692f561a88bd4a81b024c05b47d38f561f4a94dd29b0605502e0cb81812813298452f835314d5501e1c7838d06fd501637a8bfca807179c22e83c8a80317dc02b83dca7ff00ec8e7c119239e083a9fec5f724a14fee26b9266a7eb1a8407d84aaa7db17ac9efc409079d2ebe02085eb081246ba3dec7bd1c064f7c5d7534f84221b0444787d48f7b1ef46e38393071a2ebc1628d8f02a6482c1474baf87220e4c9a78baf071e2f245a48247264e37fa3ded35b27f2380c9218e0b269e38b49f28d8f27ea00f49f6869d054a1ef43f853f9871e0e4415a82b30b6a4fce009821aa7db4f7c1648e02a7cf13c40b053e388164fca9a7d3e727da371c9a785d50bb24f8a9fbc5eb27c31a9c367534fa69e054c6c793f527da371c01d93e102321eec3ea821127da371c1c7838d1a9e09b41bf8e06a7eb0e3c1c880ef01e60acc701534f871a4f9c9f083931a224d3c71482910c562f829a7d3ed1b8e00c41c693e70dda4f841c985d5048622543eb87d10f4a222403f861f01b64d3a9f9c5e1079d4fbe3539272a7db4f9c9f782f90bda086c02181cb037a4fb29f7d3e727c21d4c3b093e527de1c542898be0a7df072c0de87130bc64b640b053e787220e3419353e587220e34023821b0bc60c9c3a9876127e14f869f093e727be380c1c78391071a4fbc6e382c51b1e0c9c0a98d1127ca2bf29f7d3df1c061d4c1c88761071a4fbc71682c91b1e4884193862927e3055c38a53ef839606f41c8838d05f217b410d8043064e4fb63868160a7cf4f7c70193e1071e0e441c68af9064e4f9c0a98d8f058a0b246e38e2d27d7010c9f4c5ed04354f7e1c7839127bd4f9e68881cb037a4f946e393e702c2363c38682c91c594f9e3a9876102ae0be491085e30e294f9612182c727c738a43858e2ca7c30e3c1c8829d1c064f7e15a82b3270a16d435480131b1e086c71682d11b8d4f761c8839327b7019411a53d986ca0e629ebc3870e3621fa5e8d3d717ae0d4c5e853d786b20d9460d531183b64c429eac80f0e914f4e9e993d518de123450953d5892a122450553d3942a31c42458c8ca6334c6410644b5896a13ba9a0c6b126814f4638d8738a79f1e1496653cd83e216829e5c78d27931ee408c53c7838214fa9e2c13902c14f0e0f1819ca78347b410753bf82f61cac29d53bd818e032401453bb82da05ac9dcc087010200a29dbc6d10fc71f8c1ce53b582ca1c6c19641f383e622f29d9c6e706214ec60f891c8a6a30774245935086071b640978302a65b0dcc123932ca75f154c59a53ad8bb60f0a449d2b30e751d0e43a8877114e224c37d87430d094eae2a68cd49f9b12245454ba7830a061c7e64a5394a62e9c2a38a5694a715142a98a52a753050c27753a78daa1be29d2c16b032d041e085810703a52ace2a785510a862aca9d1c19d24aa05b413153a18a9e1544555539f82de0de40cb539d8ee21c642a49280a7370e3c0b781d2a73305bc1a353978a1e46ba9caccb3091628ba98ec12f0db24c74404536184c219dc9b053938cfa035c23f530d869e091c98642e185c24cea9c8c32f2722466296ec1df048e0d3c390816925ba0cbc9c8c7fb100d4db69b683c4a71f191c130538da41a09ca9c5c1df25b931ce6478a17091631ca330c4830922282a31bc6a90d9918d631a85b10c6d0396997866101c91fde09786d9036a1fdc1805387a70e05d4159422f80aa08ba9c3c1a1270e0ad29c4c64f04c54e1e358853aa70b04041595383828613b29c0c13909d906c612381b0a6ff0ee41db8538a6fb1aa491c5377885a4dda9bdc12f0db2495a9bcc17503a54dde3a5874f0a7a070c8df530fa61e062a9bac13924514dce0e1853ca6e302cc9b7c7b110394db630d936b91122052041c19f2312) (ReplayFast.packedGroup 6 0x1bb4a6954d78afa15ec07780f501e635dc6ae86b3097d534e3658d8b059e2baaa5ccd85298e174ca6994b9078553562be857b299d534ea50803f29a352c46a654a1a94200cc01e8d0702aa351aa50d4a11b095336353926aa9430af4a6394ab1ac2174c2bc81bf038e15ec5db8d4d041e1f5c40d83c5088252a4a5081571afe065c2b254c7a95635842e994cd176e531aa67c10309712ede15e82ed05de0b546a38d8b1aba00f434e80f30786204c40e88190fde1efc5db54cd82be341c12194cba58e3532a64c3b9242d52aea5594c1298f3534121815f1a0d53160ca8566a9870bf415254c18bd252f61738214a977010c93154aba95652bc2e983c5103a20543ec8889234a1bb4a5d94c1057a0b9ca5e54c19a8e1b2c6c592c71a9a52fe168820ea97b083c6a654bba95e174c1e294b9903a1e9ca5b54b3a96635aaa5bc57d0afe055468391eb296b01f46b5805529674a3c6a954b18bd24ceaa57c03f007a35346a394ad8bd20bcc99d54ab888252a4a5094a51afd52a62bd857f294f191421b54a58af215ec2b154a380ce0fca8d2c5d30afa15fc9fe8d6b251e46946a954a1889211546b7549f955652762a28aa2a9371cac0bd8346a9331dc4940c71925014bee03892fa9f9b3f34541549781e61a741648119244e0a9a9b5d36b0c314bde0db92f6a92b1744a16549380be08b2a48c6031a85517604a844d28b93d767ae82c705923d5a7aecf5d05a23dba214c09501ea060c226851702361ee48de88450852523e2d584aca91b18041fa547384da51caa45c11b0f761eb2a44c463143d213642687f0a90f08fc30c547f89421504a3f5485859a09b410854838dea13d2a40c2cf03024762a3fc5370a2e113464e547d8e662aaa45ac269116951ee323865ea8f3191c32d547584ee4e3aa39c2cb282706048e88210a753191421d53558dea185a938c651087903e613b920881230ec407c80910f1948f60ae814d03a547de2b181710ad938462b1856d1b0f05c429f4d81801201f26adc2c720a135562fb805707b535262fb94129a870c1411d4d39860a0ada606c13909d1302637493a8979f0fc41fc8067082d2efe01f8210977700dc0188f4a845303ec15f82a7045208425dcc29707220e3411f823d064e054c3858d38976f223c153886f06be1b0a5d9c77714db466445586f8844b08946b142298fde1f3a112c2291a9208946a1424d85d61b2a112d4191ab651cc07982c5049a0bac1128d86849b0a5c1c7839107262f3c5e9824d176d1f2e175943484971c3491c424983ae4d52112c0f30bb600fc1d5829703ee0e3c1c9869d0f9622941078a6d0446089410f8bbb0492092c938424d849a176c01f83ab03ee087c1138e1094db0e3c1c8839318122ee41238b628f9703cc91e42a381f61a8425642299abe3524a0c8297037a07146b18d5b1a86065c01f85db057e03cca3a82110f9e1f5c3e887d90fde48ec44487cb05f608a415385a90d3250ec376870b1b0208fc928422981e6046c1958d5501e60eac1c88393071a0d7c1a88c0d177e0a8c14b81f7071e0e4c11447cb81e60eac52e91f714da0cac3e58d5494db0a5c1c78a6c8f970a5c0fb838f07260e341518351176608a611482270f961e3431c808f04c951de1c7838d16962d341a88a4aa8eb099ca39d4111aa94f86322865e976317943674ae38bca4f82455c80f115529b61c98bb1043e2b8a51dca6d043e28eaa38cb5f16872d0c10f8abca8df20743df811497971fbc1524bc98b861b1a52ec38f07220e345e48bcb06a2297260ec35f18395066a0c93f91a9151b68ed946b903a1efc08c54698f1a1ee2a33c38f07221aa417182b4a7f30b549fc545fa34e08b2a0cc29b2832176c2ec94669e3f03bc78f5419a8be50646c05461871e0e44a305467a6720b6475e5463871e0e44a3154658b6a170c32f545f871e0e44a2f946385ae4e12a2fcd431ac6517c01f8297047e4d3444a54618d520b6415a545f871e0e4415e82d1056a1aa46c3545d8a2e10a2a09c0572825516e03d925b0c3151666b182691c71515e20a91aea827118c1ed4297852e4f749059412a8ab17dc30c51b9a372109aa29c00f235d51463539264a89f03d408c5431a862083a78fc0f5071e0e44a1082bb0d523c7a74fc093012a38e47128e9ea89b00cc1e1921500f5512e41387c8a89320743d3807ca88f003c10b4df59bea17542e98dd49beb3adc2ed8df4a88b1fd43e054438b6216ec32f54418d0204faa1fc5b10b7a1b1aa1ec6a72877179436354358e1a1b2aa0ad34d041d503e1c78391072608d400d82bb0b7a08da99cc38f07223af4a078e56a3db024c0594e2986562d92712c38f0726194405082649c33003c1e64e158c7e109a708c78d0f9e083a705c00f103d363e2e882c91b1d381e42588249c07175499c88949bff47b41064dc78ba21bd49304d8f8d3a50b26a7c7990fad19863308c6f090e284a688c62b0e291ef62f3881e852f380c6c78e251c160a5c024881f1c4a179c7054297a82a371c14b80371a9d0a5e2208e251c160e3c1c985e708b2353c70a82971a2218e431f825f1bfd0a5e6a794351c4a382c2f394151b8e1ef415e8393071a08442ea8e290d2a0a5c703920a9a2350d404a8e191c4a382c3e787d7237a1ebc21380b308c6037c7088d1128730ffc1e75435a82a371ca0882691bfd))) (q (q (ReplayFast.packedGroup 6 0x160c65784631d9a22bc0768e951a59146628b81d10af206fc2bd857f195a332428c858308c6122c7698c33145114662bd857d197e002c2bf8f0509863b2494788af1c3634ac1208b2c899b07442bc857d037e3ba47778ef31dca160c66084c31d8a22bc0768e951a4d119e2f58049235e53340e885790afa06fc2b7857f27da0fec07694df19f63ba47798ee51a4e3b14a6e80df0a3614645158a1f144e16142c3846508ce132c2669256a9bf07440df93ed01da17ac02491af07f615fca6f8f0929c334dc75d8ed6a9bf07440df93ed01da17ac02491af07f653342bf94dd0a2e3bfc6968ebb1d99537617c81d1037e4fb4076800b0af215ec2bf8cad199228a42458de51a56090c59654dba99a06fc0e3857b1b7636a40cc8db10a2e2a8c6d48dbb299a36c428b85790af653666648553199d51fe2ea80370421463e44486169e7b17b417a821a9e6b17c49128ed69e571aa408082e505713c7673f82bf1c2e3974182918e977f176c5df4ef7914e220275dc0df29113a5606f8a2a9ca3130c2318caa9b7f0bbc10a4d8580be17ec1ed4d3d8d4212aa3e0c8510f8132ee0339224986703b4457c57d0afe30ca3cbc7971031002e0058d8488531224665400b9ca23bdc2bd800b08523cd422688af299a3c7428b845f193930ce03383ff07e522be2148f350bca394477b94cd1e3a10e46df8049115d288e06f8463144510e60df81c70af604440c181990a2e2a8a214c5790af610a475d845d0ac510a661983bb08520af43658bb10b7a1a9c78e870d197510a621c8dbf085200d42bc857b0ace05fca5a811c887330cc2bc857b286e53542b38f1d024e2ec42de81571975002e7288ef7012a3cf40058f350872535478e8e95286e3aec01c85d71db6204c0ab8d3d1e553b6e22583c49d2b535478e8c33094a055c2bc857b19921d443af8f2b0e2a13cc6664d3d8afe15f461984c31db64a3c71581f71ca23bdc1d7878d00aa34f221ccf3d085236fc01a84391e3a3a543dd881923b63aec786c45d29493a5607a80350af215ec736c1151bf305fc2b344398afa15ec1dc9217097239b400980ef059246cc08c8ebb0f7620648ed44299ca23bdc2238f0c80173cf47288ef7012a11346fc8429087236fc0c180b70f5a1ec43d787bb103a1f5c08a800b29b137e601a80391b7e37e475d44299e7a10a421ccdf90872394477b85410eb2117ca3f4df99ca2179c02494d51e3a22be8d78ef70a2e15e42bd857f199232b4786858308c63cac1fd8eda885315047288ef70afa06fc0e3857b1b7e06644578ebb076648cc6fc826d05a23a542148f1d242e39b4a4b8329073e0e02457c1831ca23bdc22688af23b639b440e938d0f7e3c7407a8114a9b3394477b844d006a060c8ed811d114a3aec15e92431bf1534e025821a9ca315f42bd8e511e3a15fca69843f004212e2a69ce511e3a170c9354e519ca2361265dc57d0afe3cac5e78cbaa98f15e42bd8aab199e151c66a4e51a98e39446df54d18af615fc0508651087d532e35482b89ca315ec2bf94a90c8a11642208f0d087e3aec04780a1007239441df881d0f62532c05980df1a7b054c69e54cb84d609a474a94ad1bf1531e07a803529521164220845b1d763cd40c18115296b1eec40c83bea95f115c061542381be271221cd4d51e39030e2bd857f087210dc00885b3103d030606080c30f194e362be857b29914bc622a83c499c71aa43674cbb89863b6a643c0c5267d2a4e226818315252ede20194a2946b15f42bf8ce3176e32ec643848b14694a962f392a4a34b116ca54468b83b21a2c2c84c339866469478652c589ee4a0642b8814a34b15e42be8cc1191315f42bf8cab0916289a507c5790afe15f45078c85091631aa619d1a503a215e42be81bf0af63c341468d8501da057c043808b1e56498c6fc8c8519062df46198c890b0616242c5826d25012886062866d271928762bc857d0afe4b145198a1d09062882962c57d0afe4b14245849119294b162bc857d0afe32e42438ca4990f15f40e881bf01da022c643468ba58a1a2a671c1d10af215f40df857f1972338c2468c8525e228ca8d2c5790afa3304786857d19862ede2be857f091232aa2d6c57d0afe36142e985ad176e508c8d283c3103a1e9c0a98d07296a528640e87a723d5508e6c282f92845469601f82f91a992ede2d694a11afa36142e987510ebe362c38a86f5234a0af4a639295007e52bc6a68bb71ac1531e2be857b0d321a6c6bb94ab820612fa5dbc5d3176d46962e983ab17fa52ac8d2888b10360f0c461803f1a0e484c6a654aba956358416694d0a9575304a11cd4d0486054c68345ada94235f46c285d30ea21d7c6a3803d0786207440c87bf0fb2223ca118d8b0e2a1bd42d68bfd059e0b446b094c11a9916b66c78d5d0dea535c15e82d305aa50b4362811b1ac235342d683731149508e6a3803d1b0a174c1e1881d0f7e535c2bc81bf038e15eca1186ed29560af4175811b1ac2065c2b381851afd52ae01e85d30786205444491a50bca20743ec87bf0afa15fca558d61042a353411f82cb1aa62efc94782671ad635642fb86470c2e52e63408658a957535c1cf838302fe0452a11cd47007a174c1e1881d0f7e535ca118d4729ae046491c86a91aba0b14a6554a19b0a174ca558d61298e5284a5c8d47007a0f0c40a8889234a) (ReplayFast.packedGroup 6 0x1a042fc9486a9bf09b478e800b286e3a542bc857b2956537ca628e98a9bf002ca6f94e5832a538e1cf82e90705537e40a88890afa15fca6f820729c64ff473d928f1c1217e492854e38dea53860ab8e8ca9bf20743ec88950486054c68c54dd8af215eca624f1da86e15e42bd82131bb209b4a628e769d2b17542e985d11bb20be47604ce9805600e49318dd885c30f5415482e10016084ca1b8e949867191c13142e185c250dca6a800b0af215ec2ea80371866158c2b3844102fe0654674881d078a3a8c72c8e77012a0afc05b87d328fd33a601b85d50f621f6405b820d28fe025411f8f1c986700dc00585d5286e30cc76094ab103a1f64106824302a63502619c037001617541708ce9295620743ec947f057a0b341638c331ca933a601b800b0baa07d417094370ea21d7c7518ead289a39641d7809501f61a84163947f0f9e1f5c3f7878d0f9a206c15386390c7e0ca471e88c11c1e08fc02a805f1a3e3a746748bb70e2952ae76d83c508a23b929f8c5f90bee133e6e4928f1bb90b86a1b800b099e0b8474ac5790afe37646f085d3007202542258edb17262e7c40e87b10166122c6f24a238d520b945d844cf8016133c511823f048638660a98d12944750dc511800a9b531aa45d84d2b83be1df41ce9203251533a62be8ac90af22b3456884f302ae3ac476d8eee899f133c16b8759038e0c149c28347186706549614a23806e175410687d71036288c1e18ea29447175401b820d0fae206c3d78579159a15ec565857f158a025420d80b309160f1475344cf84ee4e3c00c8305046913369b783c485530f540058da91912025426684cf1b3e174c01c844b078a204c3c787ef237a36b423183db1b0a109c004804f1b2216ac31c863f1b2a09dc460823506520bf415483051b2d1bbe1cf8298899f36b4223846308ba15fc64944cd87aa07340df8da3099a367c45785e708ba133c28ec3fb02c1133e2be857f1c320fca266c3d51b52368c04a800b089600e42e983c5102a222440e87b10afe15f49478d91191215e42bd84cd0c32159c0bf80b11b5a12542468cae899b08fc1208d8d2976342a233c0a9172d107617586ce87ab002c2be81bf038e15fc23383d51b7636a40cc8dc50ba213346cf803925e220743d38a23083a368c9478bb71b22342c02a824100f910766e28dbb1b3e174401c92f1102646f42268095037e071c0cc84f1083a10942318dac883b32242e8803925e2206444788130f1e0ebc674857d0ade15ec28b851d1b620ee490b8d9703f61a7461986ef0de61f3431d841d1106214c69584cf09a201741ed4d2b8af215f42bf8cb90a8e2a6a644c57d0afe17e42fb8d91251e368a619c69d0d7e1b0439982c71b3253046c64a239b8a36ec00587510af21d7c51144cd9b8a002c3a885790ebe1334511cdb70e2a1bd46448cd30a8e2aa2266c4cd1b62145c0e881bf0af636b45118c331b4622bc68580ed27e130ce2bd857f08c631b2511cdad03a206fc2bd857f07f610246d18d0b01da288a266c3b3012a0ebc2be857b242e365c93584b903f616f42da80ef00364f7c9128d0b1b4636b4016846300ae1e444108d5487ab119c1ea8c33099a3a540ab94d50ea21d7c2bd8715295634ac2bc8cd30b063bfaa55c57b1a563c5274ac3d508ce30cc26694d502ae3a529f8c0df14213a562bc857d0af64fc474a8f30a7e3002c37a85191e2913360058efb27e2133437a81571ddd4fc63a8875f27e113360e88579037e15fc2668eef19a63b940aa80ed27291336a6a84f109992ede2be857f176d30ce0ab8c32a89b15f42bf85f90bee3cd6707928f1d3930ce1ea846700161d443af871518663a8c7608eb10dea322428b94d51d5932262bd8ccc98671d7c23387510e2a0f5400585d300724bc4409878f191230cc37a8f3502a634cc1208055289a037c7824f3580163b4c77781531a6635542318f049da715f42bf8e23251e3b4a644c00b0072174c9788efb103a1e9c3af87510e2a30cc79a8c890b7a16d4a5592211bfa054c6a094db848647aaa55c57d0afe2f3c76f4f359e6215e42be857b1d2b3c8c28b8cc909e632fa728c57d0afe38c49478ede9a57145c6664c898afa15eca554c338af215ec6668cd30a8a336a2c2c10105710f5623383d4894b34dc4578ed687ab3bcc00594d51e320f5401c802d006e3ad469b8df30bde4f7c2c28f2887ab3ce4a6a8f190d36002c2e88ef3012a322461992a51d6a112c2be857b0afe326c64e8c93078a129420e83d51025322600594d51e323bcc0e881bf0afe322475a80490bce46bc78485851e524f7c1fd80ed29c132261dd845e986707d40fd8df31cd20b862f482e0931b389c9478ed688cf536c2338c8918663ad422f898c87ab46f41d783d5084d263622580390016174ca668f19012a0ebc2be857b0afe326c64e8c93131a0f1425184a5083a204c1eac78d0f9a013c1ea8f349867322422f844d186533ee323865899133bcc751845508be30ce2bc85878af6146e64e8c9f0a8a328a233d4cd0016119c266851b1e523c642c2cf09012a0ebc2be857f0b0a161c7288ed68b0f3c240e8857d037e15ec2bf928f115e389c0768d3703ee01541208c89005a037c03d8a290f3e12943c645859e1207442bc857d037e33042618ed7115e03b474a8d368a3753340e88579037e15fc28c8f151dfe)) (q (ReplayFast.packedGroup 6 0x9c4709925f04ee38fc134809304221f3c3ef87ef04a616ac2f9407f8c22542a028c6110be217e42fb80511a4632ec03f950a85ff32eca61407f8bf217dc0288d2305fe0af42f88e1300fe4fc496c93eb0b6a394416485f500a501fe162945700a5014602884f100ea07340df92d700fd17d670983050de501fe30894f680a317dc2fc86111da64c6c2fb85f900a2394417f82bd0be20b4416493f100a601fc00791aa80ff48946a18e1280a715f42bf950480a317dc2fc8ed302ae3224309944d00660bfc15e8ced0bea168c2d4856f299a540c07a83c31026207442287bf0f4e12ac256811502ce0144121935b27e1014603f807d03aa014c02887c109a5184e308931b0be22bbc17f82bd0bee17e44408e510e1a17ac36686a91cb60b04162861291030bfc2fb82cf05a2184e57093f085ff17dc2fc8611175e3b4c0af8d23263617dc2fc85f1175e3b4c17f944d15de384c2d185a90afa15ec017888127e21cc43e787d70fde48ec2f9944f2a06184c25c4cf9862a08ea577c57d0afe0fec1f84ae19cf60b9c921488185fe53f2398c243041d0bfea1385f70bf2168c2be857f05fe4a3c9498e05271a4a74a8142ffa84e00f42d185f70bf20bfc72883c310261fbc2d485f11c2617cc9498e5b0d520b64379c2b70c27006c11d45f385fa0c1472d80f305490bfea13803d240a4fc42fb85f9175e3b4c2fa85f30b4616a42f8929507861bcc309881d0f4e0bfc7099225176e013c03e8d2285ff00f41e18819111e1b0c676857d0ade15fc947873111021fd49498e5b05fe0b541828ae08e6315fc2be928f0af61c643988aef05ce39ea676c57d0afe33e49478ceca40b168c2d49204a84f17dc2fc8baf1da65016308931b82ae53b2902d2950786184c98d4baf8bee17e43088baf1ca25014a269205284e26ec9f854058bee17e45d78e510dea13c43af86110ea21c54a0289bb29da4fc40a98b330486348aa02c5f70bf22ebc72884f1280a17c408881cd037e058418a88af29f5530e709945780ca350aa13c6f50b4616a4a8352058dea168c2d49204975f17dc2fc8baf299a540a5d7d4c3175e17aca86942729a64fc2a13c5f90bee348c2f584f10b4617c430880310486083c3eb923b0f4a01f4a7c8009284e53b40249456aa1b17dc2fc85a90be218444578e1324da01946a182fd2486396c9f880fb054a1fc491d94272a17054ca7654c3975e17dc2fc85a30b5217c417782f105b24fc4644803b01ea04643dc87bb0fde1f5410782431a4622bc7098e5b298649b2a84ce7b251e38225d7d44d0b461844278929d29da0bc45d78be0aa0f00fc94a55059cb64a3c70255038afa15fc70f928f1d9954063088518a9ff17b417192d8a9fb48cca2654fba4da384aa7cd225009e01f2691c57d0afe348c9478d12a80b1adc2fb85f90ea21d7c3088715280a3b4aa7bc2a9001617e42fb925ea967535470f525f8afa15fca594dc78552002c2be857f1b8e17e42fb94b29b8f14641548d8b29e253b492f8305232a16f4936857f0afa4a3ca7682a90016341c6b582430062055c6e38d7ca4bf53c4a7682a90016055c0a9925ea9eb469c3cf54f3847e090c689525f8baa354c6be8d07047e1bd492f54f193760aa46a653f18afa15fc9f8451993760aa46a6851919d353b41548ce91afd146615485190b59497e018805524bd52de2be857f29452ebe0a984168a3353b4a6a85e50552002c02492a308b235cc8d78d6f1aee14645d783fb1a0e35ac018805708c6090c45494b729df1e9c4145415807e50522d6c5ad1acd53b61548d46a9d31bb415e923899d316b4a1b8d6693770aa41098d46855315ec2bf82a929a23914a54864508b210fc00894ed19d226ec9318dcc937726ec2bd857f0c8a10fc008926329bd26eea5484590882469400581d1037e071c03a80ed29d21ec440e83d51bb23ad475394ad01be39dc0ce826b030e26eaa74c57b0afe191421f808f295211048d294e901be379478494ad1d0609ac0c380b6a9d352a42bd857f0c8a10fc047844123da02c4135817f042653a46e954eda4c63632a75c54d0aa63322a3fc5ef2441391601b800b0baa0aa4a68857b0afe52a4322844108b210fc047947f04d209b46ca8e3d1c8a0f1440e87b129d605fc05880df02a63452a75d4d11c6e53a62bd857f0c8a10fc010801105d204aaa3fc2a92952110401b800b0baa51fc40e83c529d151fe2bd82a90afe191421f808f295211048d2803700161ec43ec80b728fe3c740bf82bd258653ac0a98d37030e3462a75cdbb030e3662a74c57b055215fc322843f011e52a422c91a5006e002c6cf8eb529d21ebc3eb8f1d02a6347aa74c441006e02dc0bf818729c639daa73c26d059a51faa62c4631b0952ae9b780b6a31f463c40a5487915e37728f2c5f900aa09041164f1d8baa479274ac5d504190f562e983c485c3049c2b342a985520f54a1b82e11d2a00dc6744e95842615e42bd94c51e3a521c6f0844b012a53546f4800b286e3a546e9826b1b9a539ca558dfd10321a6c44794e90d820dbc35f54e98dea055c6f754e78c8e53546f483ab286e3a543ac81c71446373c1a281fb01f623041e28dc910261e3402a94df82a6343aa43cf1d001650dc74a87590af2071c2bd826904da537c2f28a23294a159c2208195078a38dc1a288150c8e230444486591c12) (q (ReplayFast.packedGroup 6 0xfc2e9890b00a51a7e02985d30c221a7c6a689bb0de600f4683890ba9420f0a38fc18102351a7e02985d30c220aa401a83c3103a1e9c34f815f23d6343a34fc05300a2174c30882a9006a0f0c40a88890c36186440e87a71026128c07a84f10d6e0eb437991eb19ce1a7c3b9857d0ade15fc5928b2b0cca132c77b93a68d3f211434f84ad0e3e242c3e644a380a6174ca66800d0c2235dc1548035078620743d387d90e1a304c2518de90de647ac69644a38c220aa401a84a3041d304ea668dbf1bd2090c60944a3857a0b142518e629827057c69649958bca48e42e186588b5f0b6425144d189a2373c1658e5489a30b141608dd289471d640e386a9060a391415b82b5073e006c9124421873e391208accb119a2122c516400d99c6388c308931b19c6388c0298611252a003470785d324be0f0c40e87a70b5e38c408a869924f20af421086ed0d9a17b46e4815f1a2653cc8f54421822a16bc71884d11c3e338c711857d0af61c3466284a3199904560068e0f0c22497c2e983c31026211494a84d11c3e12b440e87bf0af215ec08a817f0842159c71344218b5e38c42bc85470842152c64f45af801a383c2e9929524f2134470f800d1c1e174c34d861124be0f0c4098845252a12b440e87bf0af215ec15e82d11b9216bc70b85171cda389a36cc6810ddd16be029800d1c1e184492f85d30786204c1d680510af615fca688e0103f21f3431c85e9087e004410d442189a2387c00686111c1e497c2e983c3102646f4422881d0f7e1ec422092950af615fc6a9818302360af42f284211c2e53443228e01087e5034008826904363722210c517291e5172006c4d11c3e338c71180530af615fc00693ed1c36108470b8463195a145c7868e268843386c689811103a206fc0e394af1c4e06646a980ed0306508a006c4d11c3e338c7118053075a01442bf8e310ba21a6c70d851d1c2e118c4ca8c690812344c0068d550c72512a006c02f00a6015c2688e1f0d36174494a83ad00a215ec2bf89951aaa32b44148821001a16bc0478421087e385a268cce300a607342be875f0af615fc1dc84a1242e0c4470d926b0972170c010843f1c2e118c6558c130db204bc94d84d099c707340df861109e246ec70c8e0f245604446718160a4570aa46a94e1980a6014430885d324be48aca7694b309860f0c409878f07ba015c70c522b8c22497c2e991bb00a615f41e18819111e48ac70f84c318ed1bde08a84fb0dee059c0ec81b50f3a220c43884650b2148ae2be857b24554a562be857b01ea03cc70f94c91c09497e01e803f13763722915c3b9242e53347028d8f1c6146ee8dd805307a61844278840ea37748ac70b80531e1a46ec713522b80a613c41e98611245652bc207522b8c22354c15481111c4e15e40df81c71aa606640c18e1b239f160c5524ce3808a13c43a8875f0c224c9438a8ce318fd46ee2bc857f1c36118c2c18cae9e6b03cc34e91bb1b1d38f60fa88a5245622b2671ce310dea388a3f0c759038e01941828d43064e08d42de82b5073e481212bc7510ebe184415e82d105960b1412b8e311d3239c4182815f0e2a0e7c193425782be0b1416582bd00a615ec2bf8f3519c6383c73b8e5900ca0c146a1938d0d520adc15a82350b763ab40108329066209c421f8e3d1d46025c31f839f04ae0c9c3f086ed10ba13ea671c045236617aca668053058a0af467191cea44b08d4902c277068d473e08885790afa06fc0e38e691cc6130c0cc8d5d03062abc2c18e609e6b0b1415e8eb11cce1aa42f586ce9d8b12145934e51888252926dfc5ed1b7d220600991b28a3b1164061424b832e159a03fc02f23d5014e12584cf00a6174c570804b0ba239442e78611137601fc40f851d2366497c22c8ed71d8a533421c950280a7092c26792330c22092c26789bb022201fc0e681bf15c20584308824b099e26ec0299279057a50d472882cf29822202691c1110be707340df81608a3b04440e681bf0a3a46ba267c57d0afe133a125c24b0c2217ca570c57d0afe3cd22fad45307e5092e029807f1a4600c412185d50496473a029c0f501e62b84a8186b300a5092e2fa8ed3057a0b441628e5100a61aa41254e45860a0c9a440c57d0afe54222fac07f02220bfe0df81cd27cd01fe440807f0bea39ec175807f05fe384e2de85b10d9d33b617a93ea8beb220417f85b124be33b42fa8ddc99db0bfc2de86110baa39145708bae991316c42dd8658975f0b2c01d826d28252b862be857b01de03d425f9502910315f42bf928f110252ec6e4488180fe5334308888129da540c07a857f0afa4a3c02888af1c1e174c01e83c3102a222403f82ff0b7a16ec2d8925f28e6382432c86810c2e1bb417586c8910301fc30886138222146203fc2ff0b7e1d442be875f0afe1844728861300fe4a3c5db94b71da61c5437a8e1b0f8315e42bf8cd301164e52309c57d0af61a6c34e9503242e014a03fc61100fe17ce154925e80ff384c0328e510c26377403f87ef05a217cc11a85d104ee38fc0af8ed3285a228c3ec87c104d2497a03fc5d1113601fc168942d02be3b4a3e0c1f5114a01fa309c2ff0b6217d6021821685ff17d417f80528beb32ec709926d260a01fc2fa8ddd0de6394416486128de70bbc9f5461382be0c5418e8ed327d62ff437a8e508beb01fc01d82c50baa) (ReplayFast.packedGroup 6 0x1bee45586fa89bf01bc26f83f6a7d71e7c03d53e78ed61af437c53e5a04e0b2483e48278fba209c8f953dd861608ea9dbc15f029213b299bc1df266d0f76409878f07b94ed608082b6a66f1df499b938aa4b7496c03d40b996aa2e8c35e8ba0816b02e400180b4a7570b5c0cb537980664de2954d2a923b54e0e202806729194de603d921511654dde04780b2a6db206c70c4b6b86ca0d345b55363a8d2046a999c03300aa4794a7a807aa65f078c0cb5325807a1a7491b531b83c6159a98bc06707e94c4e34e80f3054d4bc69b583c4a5c72c1c1b98a3ca5bf006413051d78756475a94dc5d326d908a63508228a52b076c9db47f78aea1fda935c03d1db546d69ee91b4a3470b248d14ce38bfa338a456c10911591cc62ea8730a4bf179432c522b80723b6a912c5d325413cd61648f3497730bc45dc5217806a52028ffc03925e147462a393aa88db031423651cf82d24c5a448c373112146ee0ee9312843307f410c517f8bb6392a463c2ed118d414e1b392e29e3b00c478e4bbb807e2eea25ac6e10969413e1af93b49e2b079c96f4ef783ae4cca461c1d9265d22f61d588c283df07bc45e48a583ea2292777c04323613a3608889ba9c57033491f400d801a38aa725c03f0789388e10182011c370dfc1c1816f069138662e988b29c2f2c642458b209c1f175c1e14e018a4a10f26adc0fd0255020e0f180829a7b1ba49c145ff8bfa17fc3b340f98c0603e2689c5e1283933c636b830099db15749b44c6d991628442458c6c99cf07040dc819899c719042ee85cc994b157c25e4c958c0a0fd2641c06b03a5304e0f180c903a52e562fc822c96572cac16282d122592cae6ad9072952b2a5416382c520d52a5682782d1224d25fe4bf912f05a2414a4bfc2c7058a41e2463c2f927c92316934917f047522b60e381c510fb4d0415c47e18afe03340e9471d8cee1732378c55b085a4ddc2cf81b7037614f43ab91be8c2707643be93628bdf1df4463446f817e1234332846e89471aa4363443983d223149dc857b26f1106e0f1921887a321f440791fe84af17bc1e8424d8d3a0a92061c2d10592373a060c1bf038e15ec30880c3018253341268d7d1e2a0aa40888f0d03323ca40c18257083652a4777441b8a2e113454a42578c220aa4794843908b23bba126c0c1299a093412b8f0d1e31095e30886130c22014c060824d0986106ca7680f508ba1844a76805100a6030c060824d08360eec2be81bf038e35fc0cc8aa103023a3c2f98ced1be6095c01a81190f7211643c78ef31e12118c1eb441b8afa06fc0e3857f294a4a8c0cc841b09461bc454d84831e11128e2be857f192a3c2423184a28de335fc2be857f015e3c242418b94883715e42be857b0afe329465c8cdd0836128ea548ef2849b014c30884a3098615042bc857d037e071c1268aa1033204441548cc10a33160c6b9424d898615e42be824d0a8e3302251c541299a15e40df81c70c2235dc1548183022206648e78efe849b15f42bd84c3197d03063088519049a030c029800d07a6184425187e1081e1bc435494ff018203bc18284ff85b20ada060d38d0ba600f41e188151112206442d881d0f7e204c006805300a249e415e80c119c64ff427d84ff0c2e081c77f857f0def12245bc40c1908a1e3c1d680510afa15bc2bd8de519d637a426184fb07ae0f7427b8c8312fe0302378c05307a6184406187e1081e128c12685d3007a0f0c40c885b103a1efc40986f724f20af437893eb11591bc637b805303ea0b143788e608def03bc25f8b2a8de333c4422878f075a01442be856f0af6533473184c309f60f5c1ee84f71906030625586f1018201742c1871d0ded22b602987e1049a174c01e83c3102621146e780f3299a304a3f0c4a3049a174c06187e11cce03cc93c82bd058a4fac6f747e1801a128c032824d0186014c2e9803d0786205444488130fbe15ec2bf938d0d5253fc78a8def01ea07d493c82bd05963a343f083051a861bb411a82b7056a16ec9fe827100420cc421f82071c9622b47774ce38dda1f82609c2c51bd2130c69e4b2b81ea03cc731471f81e60b1493c45af965613cc59744bf8afa15ec35384be8947044406185f2849b0934a668eac849b014c0618eb1098615f463b805307a6184420740c38c22146406184a30bca36fc6ec85d5299a3ab42d780f51ace093438f82bd058a396438686368e3f00ec8e8820e849b15e42bd817f0306159c75a40c3aa02030c01793ed1b7e16bca66871f1dfe379407a85d51ae61c34a39824d1d051c7e02981d1037e03b460984630a3a1c7c6b74c1380a215e42bf8d55195e287c3c780df092a221c6a685d50c31030e9f6861101860aa468340c3a99a4fb46968d0719c652940618c1299c7117422c8d07182734dc21c8d268e3f037c4ea45af9b7e16ba34fd49f154916bea0287cb094616bc2ea82430076533434f93ed1d5a39dc6b380f528e51a7e69680f5182516be0df81c70222065c0e88dd91ba635349f681811a1e03b4a118de489471c34126861102ae53b401e85d3078620743df84a301ea1c3434f800d0b5e1c7c121815f18273464a398d068e3f03d401e8dbf1a9a374c268871e964b09dc19893050b76097a485c5e519f51a7e34f803f0ba61844386815729da0f0c40e87d9041e0af4162890b02be4df468b490b8d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x234030806708fd4b860f98298a403019c04646fb8df60e723fdc1d506e602a47ae464d80920f2a21bc64d086d1f9e321865884e7050c69e91d5280a48020d3c34f048e1dec33387e704e6069c0d693908fcf1f9c3f287fb100a0cbc0d192e0944328849c555758182002aab9c1ed0a2204763c091c8822f176c07a93fe800b04740028116880b18042028630aae317742dd86430e1e18baab7c1f5047a01546a7cd4f04151a2e3bc868aaadb47dc997856caad704d421c556983d2049c9dd8196aa371dd4a8d4e1785c6385aa98c0331c1d1cc60188730a9df1e04a7754058c1a501225ac13d09691a3634695308bfb17f42f08630a2f331ec63f84f318ed44de5b1821f168d2e465c48b8f09122e4287bd13721d2504c8544c9580ce3252861d0c321ee08fc8bc55678292074aab2d0ad2ac740341349112a1d34564874823f2151557e6258a7b0a8e3122872d0e52abe429aab0c0452365557e11f914caabb179c1e7555b8aae406643588168893112480c454b8a961544664543184d24432a09c5db007e50c2567d413159d3f667ed84431fb155667e9826b20f5555e496836712d955568b090ef047e42baaa9d0e1214208fc89d50f5a2de08fc87a503da05a40f411f9066a02f42cc879823f22d93b167f58fd7047e405a591cb232aa6123c76250fd84d238f2843c1f124313dee7bd9087048608f487e46078c0e08da37bcb830dee2e027dccb6d0bde2e027c4caff0bde2c427bccfb91f1208fc7bc4b2396522c8c59b5413a8262b12aa9cb2109122c62aa8c0cb01d9553e57f8ac106ce28fa51ec1df1479553658281d7148928f60ec8a3caa4b5494631554b96e234ac5cf4e15812e3852887cb7114a20d445b34fe584da099c7f24fbba01242a4134910e9f17099c7a24f7b9f163dec11f8fba9fdb3f8411e8fecaa8f551c7a0954984d63db2aa3cf4304d23dfa7a1cf43047e3d4a867cfe104823f4a843d0cf0482421a9a6cbbf0bb600fc9a650bf8bae434a840d0bf04824202aa2c6072411550e2e983c0aa8308fc701553f847e2e52a9ec033246d138e271853ea6670904999552b847a54aa7bfcf97047e3dfaa9dc69b0d8554e6a9c8faf1ee208fc7c15539aa7242b4120907eaa7308f412190ecaa6f20ac213553585e20582a99cb0b09062c42a98c5fd2a5f1774318552d848601da9a5d34b0a2946068c08c609f0f420c7c34c71890631c287cc2e902c1436686c8241048641ea86cd093047a4362841d0f90482090c84150f9a18e08f487c552b80aa01de0188076aa3f00f491b46b38d66547a539ca7314f22db41ad8c1a993b151c64e4a7394e60d9c1a88b6494e7293c1a78a72a303460464655298baa42eaa93c77b073954962448c58a5971de496552d18ef61a1c96892e0a17709a485d55058372072407654fba9f6113c2229132a9f7450c221913891730ed41d984108a93152445c544b8a0a47228fac36523ea53ea678c60528950cb60e081c9014604d20d5ccf103560cb245cc77106a6473c45c93d0a7cf122c61751f58aaa47d2455c8ab27cd4caea82932a86af0d5c1ac8a7eaa371ddca8d53a791564e9aa91c2cb20e554860ef8592a6eb14249ba551f821a12f2a8ec661141137fe6ff807ca93f1d5c3ae949eaa371dac62b53ab82de4eac1a255198eee4662a8bd12d057e4322a8ad0a7223a0b1c8a755138c0a0fe2a88c0cd08f554065f58be70a8a2f92920c54718f1478630283f08c930d341b1836514ed10ee324843a9c2f1aa492049d39c2e54444e947638eca1d8ca808c7523c1544624189d0aa1f01ac1fa550d8c960982a85c413082e14241fc53b7a62e4edaa84c09d03a5541e2849380a91f30dca478c2caa0b466c9e855038a8e059c8e955018c96097aa7fcbcf081d24a628893cc924f24a449385cca9fb17f431854fb83ae0d8c8cc54f983ba122c2c954f782c60d2233fc5bd0b8619faa7ac1b909d51cfe3b581d90e7d53be28693b0a9a7190432c473f86e2154c35e873f0b1d530e9eb871b06be22c439b54b78c82196a8f7c03123de3c7238ec67b0e394b362b092cca9670ee41da84e6a19b0b3c86654a18ede5282a52c171033152862a7858c90eb1af459a473f90ea21cc453889f0df21cfc9274c7581320982633d2650a7d20e6633848318e911b68e7883908d9527e29f81c109dd524e35e8aeaa56b4ad4964548f890630baa46c36b14a952065c08b7909062dda4e1c9c70906270aa39c33104bd51a63ba8592a8bf02ac527545d8042006c06c54538a021682817c1430621385e2c084911c2d224e3ba86bd0aa6230c1b88892967b1dd459e497f92fe40bca2990d296572cac86490310592426a9f8d4ef00f52fce5f993f0a8af019c23d545385920b4484e4827904e5072a26c55306d649d23d0c1c106211e463d08790a78314f429b817524c940be4bf9034952b2a548174077a78201da92dc05724b65152a25c3df0cfd47d68fa8806a85b00c478e805723dd509e01f820ea847517c3e7541d8bf6524aa09c489159942ee01b91ed0fa608327aec167261e4b22591c48316453016389863497e708147ae8f69058a3e8a4fecbf313fa122c60249db93b6274c84cc48913b140be85d902f05924262900d201062150360bd8348a80b01c490453dd80da4f729fec05526f11f6e2fc91e50fb618629f8cf5d1ef9) (ReplayFast.packedGroup 6 0x38e07183d68d0f15dc2b985750ae231e46568cbf199206ce1ef8501081d038e6fb8dc32b6a567c2ee8df722fe204c3c7881d0fb21efc8de80750aee15d40718dbd0366013c03383d91db106ce2e7803f1bf63c6c08180411a0245fc40991bd0b7216dc2bb85730ade00a404784251dea027c04d814481c71d1c2bb8573035206cc39e88a50d0e225c3da80e30da209a4052826d10de393c2128e931cd60cc49298ef49bef17742f48df69b8711446e14dfb87864aec69f4dc38bba360a6c4c5770ae2126440bc817077934fe34d85730aea129a44ac06501f117860aa8d9c87af0f5c2f095af1d7d17861eb95b31b8622542f08d8908a638b479b8f2128523a5c7974895912a179c1eb84410791225644a8d3f1e760f5c22095b31b8638bc7908e971e5e0fecae38edd1052015c3d382571bf6362412180df2a393a5e2ba857109ee56e442288549c5f179c6c48e2d87ae110422384531df23cdc3228e010022207a58ec6451c0122561eb8441108301143de45ff809646c21ebc5ff1d7e15dc2b983d71a7e210479d889510761e3c8de85fd1dba362458e84590d263be258ecb1904ae090c6fd4b198aee15d45848b1907be2c7244ac3d71a7e15dc2b895b690830f5c69f85770ae2570c1eb8d3f0bfe3afc2bb85752b8217fc75f85e10aee15d42b888950d02125c420885b1c5a4a0c3198e2f0c0247cc76e4e2d8aea15c4376871309fa3cba44ad5c90c62180476e43d78bfe3afc1eb93e31e750f5e1eb883b0f1e17fc75f80450bfa3b74408c3ff259917f62bb85751c590f5e2ff8ebf008a15dc2ba8571092e126434080db07ae3cec2f0840b02be18c431a85fd080a0524ab995a9272232e21ebc5710aee126406d84970d0217fc75f80452b66370c2ba92cd258a10241ff8dfb1e5e3b742fb83d7105220943ec885b1022185427a481180763a5c44a45ffab66370c2ba85710bfe204479745ff8bfe56cc6e1803d0aee15d42b895b1078a168c2e98f3b0802103476e8d3f07ae570e6c4882301be20fc24c55b18bfe15dc2ba85711026207440a878f0fb220f424b84992b623cec200840d2b8556c634085770aea4b146fd95b11a7e100cae655b181b656cc6e18e970e614b16a5d95b08bff4b1479785ff2b9e177479d55cf8ae215dcad98dc3007a4b1479785ff0b9e0f1440a883d0932036c24b86810bd237ecae794131d2f0b2c3778e96ab9f090c0af8d3ea58b56cc6e185750ae220469628810ab97216c27b45ffab66370c01e85730ae217fc79b83bf103221b42ac81831b11340e26b8c768bff56cc6e195cb1e4215dc2b885ff102620548de883d092e1a0468155c98aee15d41eb85f10c61340e68185730ade15d42b895c918be318462e85270b2a1364a5b8766ab9315dc2b9845b2b923be2349c095084917fead98dc32b963c8401e8d030aee15cc2ba8571078a16942d185d31e7617fc22d8ef91b12108c4168821107a0f5c24c8edd01be180426b8e211a7d17fe2b9856f0aea15c462f8c6118ba149c2ca850309b21a4c2ff55cb807a0efc95d95b8ab7b060c2ac55b98ae615d407a84a8ab6756e4ade8ef92b9620ec2bb85710932573c79d95b31d7e4f8cad8d5b11a7d57061fe95c0ab9f56cc75f95b92b7a3be4ae5883b0aee15cc2ba85710bce362424c809501be109469f882d28722084ae6ce2d1db9572e2bb8573237a572621280951b11571e2ba840907f634fca008edcab8b1e142cc55c39a7e570676e95bf80ae0f62aded5b31d7e56ee02485e708b2207aadcc4412b664a9475f55b58aee15c4ada55b3ab5e56cc6fd81531a7e15dc2b8917f102a20f4adbd5b1093156d68bf88170931567e2bb85712b3d12be35084aeab6756cca5d8d3eab67011c2bb85712b6236242288499107a205470c91b11e7556c606f8d88ab5f11446c4551d805a01ea93ec67324fa4e3a5f8c495091a2fc2330d51d0cc231842458c58a4e3028493855ab80e256aaad6c1ed0b35189e31386210b9941363c286730b3e06ec23f502da05a0b44163904ca8bf02b4a2f55ab8c1a0fd2ad4c6e509d94e2619c9388a05b40b41649096ab4f4d0415a48278986209aad2cc8117c21af463f534f8bb24d3aa14c45d2851568e4d889af0d7a2502355c6af0d561d9aad0c6e10ece1abc277559fa2fe205c24b559d85ce472a8cdd19b065d127e24f8817907e205aacdc6a50d461d9aaccc2eb2b2f1c2c36553a783b61ddc9d3839cab2b07541b980a90315564e0ed8369233156461a2810f0e561c9425b52c1818a4b02ac7c6dd0db61732344c665091a1a22073c1db01cd56361ef92290fc7072423f40e78fc6039a14fc29f060156263bc9588ab170f7c9c9558983ba12542c955879dde03b2011c023087956161bc9398ab07191421f558187e24784abfc6090ecd17fe2ff862c90eb21d4599434d97a20d32abcd24703314b362f391ae8b3b1e04288859c83df15849ab81e70af207bcabc80cb259a03b48c9874f0b3605540a58199273605b49dd8c332afb07fc14255798ac207cc9ab8298a6634cc4188406b80d60fca0f7c56126ae55e40f78290aaf7076c8cc434d98760d346115579a6ae0a4a97fc1db25fe038a5e4c5e5179219628c9c5c50b6e19625b5d1932af22dac5aa557986c20d3c5e9519396e2464c5ec5577aaee2f5c1b48beaaaef0d841b78c3aa723)) (q (ReplayFast.packedGroup 6 0x207c12b92a5005601146a58d7b1a8a341416882430dea1e4c03e800927fd1bbe0a7885f04ae1bba42fc003109f011440f46ef829e4a94377482b8c86191429b46ef829e1274377800307ae207c98080111056111c42780df015a34c46848d0d0a5222943ec885e909f15d42b8884f07be33048438a26909f15dc2b88caf143e4ea4a778eed0dea32ca415c575193615dc1ef8c928f6b19142e646ef893a184400184150791127600183d7112e207c008802b0092011402586ef26020fec4158d3f109e17f441488230f4e1f6441f8b19093a351468480df00ae479a24ec5770ae236bc4528d351a0a02b4223849d0d021ed258ccd4b1bce37c42238b1d1bbd213e76a8d691d96111c58e8ec29057213c42387d9104217f44158da11b5e376a44bc003103e0f5c02480450096225c37784531a9634146d787cf26021e3c1fd85fd1ad1225e6a284530ddd20ae1e483fb1a4106ce06f8498829f06cc0a746ef8ae21bba40bc0390d2620ac1e241b3800606cc228844327c235b22abc68f0ecd06ce1eb85d10aee15c409f8681102e125a0a7cd650006053c41d91bd16321a4c44b414f80062dfc06f8d1d2976375c0d9814f0aad2dfe2bb8571093a126434084470cb619147504557800651ec71d842b112d06ce00183d7036609a4a3d8e3a8367539c73a86110366155c2298eb2885715dc2b980970c7e10aa5bbc5770ae615d42b88cdd07be32f258cc447112f4f8475040038bce000a42ec83d1059210e3bf86df0e291b662fe8ed089fb216c27e45978ae615c42ac4155808a0ffc90040e38ae615c42af85611915000e1eb800302aa165c22085b50bba17a475c8dd71aca111c75086d91cea539c3e787d70f1e48ec42e85fd0a523a6c7578d011d56485c6ce80e30bd2375c2ee8eb91cea539c3eb88430aee15c4a20849c8db3177475c85e91bae35942238ea1088216cc2bb8571027e1a0436c8557015a09a424e8e3b1076028470088971d551b6634085770ae615c43e787d70f1e210c42e85fd093a14a474d80df015a3abc68e840328be2e046768b7e8b2f055400183d71aca1b6473a85e91bae177475c8cf70b6215dc2b9856f0ae2539c3e787d70f1e46f4421885d0bfa1a4c24c8e9b1d42037c22d85291a3a3abc2018c5918c2317c26f84730b2e4d7a0d9c5770aea15c45c68b77171e06cc5c446d98bd2375c36c8d650aee15c42ab87cf0fae46f442184970d021a4c09f845b1d41155e4528556912f211469f46d98bd2375c2ee8eb90aee15c436c8ea108b604fc340849710761e3c2fe8e9b1aca09a471d80a128ea383411f8b188db31b643498d648db315dc2b8882d107a126424b80db0db1155ea728d9c8a5315d42b8948282ab000c0aa85dd1d7113de42b84f682ab000c75983d702aa114c6b241559d6615cc2ba857102aa3abc37a84f510b221ac2ab85590e6605fc73a8d650306538c6ce41559d6615dc2b985750ae214a4755869b094e211c424883d10d612642ac81551ac914a67598529112e16d42bb8575196e17f474d84d70b9e12da65bcd650aee15cc2b88825104621b441f8559093205560c181551b39225e2bb85711b4e135c74d85fd104620fca2084968ddf369c62d8501193d14a67508d6508be1a4c6d3882d09ae20842fe8e9a82ab3594071c0df02aa3472001c3d701c614a400145cf885a32aa001c5cf0bd2000c2278df1007e1bbc44b8cb71e4d225e2ba85710dea225c1e14cb78b9e00fc6fd8f170b6a4fec6dc82d1078620743ec873102be34d2377c03f1daa1b462fe878f23ad000e2e785770ae615c41de8813102a1e3c8de883d0bfa125c36884190d2610942118003011e025c2d586ef1ad2173c6fd8cfd1af635d42da85b327f6135c25b92e904c6364c16894130c2a48da377c5770b9e17a41de88130f1e17f467e85b30ae615d46f68ddb1b6a372c26b826304c24ba48e08cb68da317a42b985710da2376c76a917f2b6a567c40c80db0d0221b42ab87330dde39e2368c5cf19fa17a46ab8d831af61b446da803f1bf635d26dacde71a7e4aec1de4daf85a21cc26d3c5751935360e2b985711bbe3bc48bf95b52b3e206406d868110da155c39986ef1cf9355e2e78cfd0bd215d401c8dfb078a207440c87d910da35446ab86d109ae117c64d4d578ae615c46f38f1729ce1564742817f0306538c6d74d518ae615c46f68f2729ce1564745817f0306538c6da46d189ae16d42d88575096e499400d83f9085a326a294c0e307ae16d42e785290da2114401c8cfd1bf60f14409878f237a17f434985e91bce376c6ef8ded1a03149426b84b68da314a43684cfd8aea15c437a83bd112f4a0427a46d18bd2352a294c0e307ae14a436884430882173c01f8dfb0b6a16cc6ba8d6d1c02149401084bc8da3173c01f83c52b3e204c34091a7237a04fc2d985770ae6116c6b68425000e023c04b8d5704c209dc138953f1aa114a62e7803f1bf618442dc85b70aee15bc2b88451078a56d4acf8813103a037c340878f237a1f642fe86930f6a1b4467e8ee71d86019c09f86870a52156c2af88971b4e01040818029028a03446574897914a02a455247b59a4a1b4622d813e8d2715dc2b9869281c70f5c07185dd0b9e34ec3688f33089e362406f8d828da3173c0198dfb1e361a1c2bb85730a4a3bd422188b3102646f421280951b05) (ReplayFast.packedGroup 6 0x53e2b881b90ae6008c3a6874f00061a9c2ba8cdd029e0f7c64541b980461d2c3a780030d4e06e421685c30d2e213a211c3fb0d0d06e623c853f237d053e41f847e8047000c2b880231076053c35381b910b20f7c63d41b9804615cc2b88cc90006053c353883b004606e409c842283731a8c354856f0ae2566c0dc91fb1c4a33bc6798c2706561f2c67a414f9076008c2b885290bc211f44d484030e3a1c8c21985cd0dca053c271447d9076008c001857108fa17ac2ef8fb518f511f641d85290bc2008c2b78571135211f22f0c3b9076e0ed4377447d8e3a11f465b86d90b9a10cc8df81cf0bc21d9a294c0230a5125de2dc865e9077008c41d484f8bca195a011c0230aea4ab463b482d82f61cac1a248218e6a22ec3f1c80f23311ed622d93e08e4f103c42784148047008c0dd944a8bc31d54270853e829f073c0e4856f0ece053c1da83eb07be000c2b889850bca1b620a7c4ef0a6211e2011c0230a121784393814f0ae21f8c3da91be8fc7000c33985e529a51ed62168c608bc311040a780030bc210cc3a3c5e50cbd1c9e28280228bc346fc20185e08d0f17ac1e4414f8046142401185730ae2053a271c67b07d611fa0a7c5051915008e001814f00461d7427186778d4e492a271c75d2966000c27185e50e39008e0a780030ade46fc23f81b907d6008a271c5730ae24aac4da4023876e000c27185990bca191422d802289c7000c2b98571136a12c61db85e50f69053e001856f0ae2053c8df847f076e10cc1ef83eb080606e42e689850b32149458c943a8373566c35386a3039613aa0a7c0030bca000c0dc86a70eba52cc33b867b029e1732201c5e5000506e63ae8b8d16fd053e339814f088252da0a7c7570ae2053c0e081b92392264421684e308f5053e3ae8571245225dc3788984800712c420192ab0962100cad684030fc612c40018785243a053c3a38577035215746228cb519622a641b592d08c5b1d3c3a6958c88fb16f42e083eb196d000e00184b10f0a1f8c37892070006053c3f1847d0e9e12c43c087850de211e41ef83eb079218b44168c5a88fb15dc2ba8cab0fc612c437886870806000c2ba8c9b25561e146618493144e481c23e468789621f8c20185750e9e16649d8855b19361c9c339882089631a1c67b85750ae233f42588687080615d42b88d0089631a1c3f18403000615d42b883b909621a1c67b85750ae233f2258ccc1096226a465b4d0196fe330267ec3df198105d60ba802899ef15c463d4cb78e3a11e423f8433039256a42e64c5f8ce653f25c6c75708e24f1c275453f838611cc29f4b7f89d2139c0e4875d08fd2c760f685a09633047436f94f4912f4d4c8cc4023804617323f1c5750ae632fc201852916321f8c1ef88968fc707b48e4874d0e9e13b43f18896963315cc63c48978aee15cc656485f8c8a10f242cc47908f61d7441fc1c909dd1e4e23c847b0eae4dca35ac17b243d100e20187930ae23352201c7930ae615c466487930aee15c4657800308061e4c41f85710d6a11e41da89a90e451ad63ab875d0006100c3c9883f0e821cf42b889a913561c7425885371b0e14fc35a8541154a05ec14d8c27209e0d7c8ce483f8f2620ee2ba857119811e4e2878792905b3bd42218eb89043289c2498cc28f2714142ba8c768e4f15dc2ba8caa8e4711e48df84d707d6070c36c853e8ddf527c23c46d98e461c9c2e645e18ce652da2e7c673237d12662ec8733059a54ea201c4030aee15d42f085cf09311a1e2bb8571195d178624c85050ae210b42bb8cae8933126428285298ae615c4664449d809246ba24cc5750ae632fa211c75d08e213ba201c6450006197a1ebc4d70a4a38042e184b6836709dca02414f829e1264294849d08820f5c6b28ea10d2620b441e81b302be34721ebc14f0a52127422083d70ba2000c2bb85730ae20ef440988150f1e46f4422883d0bfa34fc24b86810bc2108c1de8815107a204c8de8575102e1e4c77384031a0517866b488171d8514a60a7844107ae174400185770ae2191429483bd102a20f436c452987ae053c24c849d0c8a110430880030aee15d46b285e11d3614a468e81b31076211469f8eab09ae173c34345e18aee15c42fe86ef104514a622d8eb3088215cc2b885291d5634fc424886b0ab2060c2f04529880615cc2ba84d7294610b465f449d8932053c1eb8529088217442ba8571093a1bd467e8d651d421a4c27ec4fd106114a624c814f08820f5c2e8845b0a523abc6bd83bd1b12207440c80df0fb221b469894bb1aa114a60a7864508820f5c00185770ae214a442c86ef907e1b66a5c8496893b3abc6bd88171dd912660a784410006126422e8459093a35ec7768693105a208441e81b31a6250e436c449d80060f5c9ef86ef1a7e211c424883d105e12743c9c1b30d26349224ec5770ae21272377c5770aea15c43c98d750dde35a42fe8823107e20bc24ec4970d0212723c9d3df0aea1e4c3498ee71a4a06cc41d878f28021bbc7614793a7be20c4416886d107a06cc69a93df0ae615d42b885590306342402491af272e142466041b38aee15c40d946ef87f6340a24cc14f0882116400183d70aee15c4294885510b21e3c8de883f0bfa126424b8681093a1a4c06f8ec32872349224ec5770ae6108e6b684230c7219620a7c3d70ba2000c0a7849d0dde))) (q (q (ReplayFast.packedGroup 6 0x14742648ad88a3b147414b81cf037a0e4c1c6829d051e561c75b824115b62b5455b82e7069e39ca28ec297039e06f41c88393071a2b5c264c241051e561c75b44c7a976346a25fc1f700aa4f2a05bc035030202da17ac5f90c3107ee09b83910dd21d9c1888315067a22b2070ca911946154c64f40a781c237cc05394bb1a6d029e0708df324663c246bf80df037e01d40e880ed038e03846f981fb1d1a06644dd802f0dde14fc005857d0afe3ad41d584bf0ba638649bc8813103a09043d88e270f2a4a3c20988d11382029c3c641fb9e1203846f985e305ea3ad425f8d7f0072132469b80df098e20743df87b10f2a46c410a8047057a36ec29f81fb014e046a264c0e11dde37ca263c2f51d6a35fc01c83bf097f3c242288d7e85eb03842ff8df285c707e4049878c83f70af41d5853f03f651b479c41fb8a7e0af40708df305c60bd47348e8f03f6060408d87b90f1a1bbc7778d36875b123c5cb43318afa15fc1fe802281f3118c58540e181f233fc2bc856f0af615fc6bf8037066234dc1d6859b27063b5c28e8eb50bb61d1420683c31e123ca440e84510f621e5406d80e101ba12fc779845f012a118c50e80b70bc2325c64c84c7099218ec31e81670b12495a25fcd7f006e03e41d6859b066234dc3a28f090a3a3ad42068f29269a15fc9c18ed70af6560c01084bf1e32130c34a8a34897f12fc9c68f39058e39a23cac0b323da025472694d11de51d166bf803701f20eb42cd851d1d6a0cc469b857f27063b5c2ed8eb51afe15ec2bf8f0908a21e541e1881d2b061d143d893768a3b15fc1988d371afe00dc07c83ad0b364e0c76b840b0a3a3c243cacef30afe118c5bc47458af215fc06d84338d2a4f4a1d6c4331d6a0eb428e8ef28b33125459343ad866234dc2198eb5115e3b5c2be857f075a17642ea8f39001653349f6840b1e123c647948463098631aa1d6cd7f012a0cc469b84331d6a00dc07c81f5041a1f5c3d78745075a166479c4745812a22bc76b8dbb0552470ca6a840b1a263ca478c8441098602cc06d8a0f1e11166629f82d127fd0eb63e788450fae22bc76b83ad299a4fb478c8f290986166429f87990956013c02f86a12aea389ca488e688b334f8c15444339afe00dc07c85db041a1f5c40d922b1de616641e243319afe10cc79c87451de60cc428e8eb48663534472680930bb200dc07c83310b321e069b888b28e8b10cc79c85d91afe15f42bf8745047a389c9478ed700ea35fc0e881bf0afe0cc478480ed29111d16377803701f208343eb87a5066201ea219c4330ddf15f42bf805500ae2632219cd7f0866166477984471e11166622094a8894b130ca0044339afe1bbc77994d11c9a024c2cc8eb50bd6533478c83b1094a14fc07d84331b751bbe6bf80f9075e02542cc8eb5094a14fc37744339cd21aa421944a5806e03e40fa87950f561292377c5eb00ea35fc0e881bf0afe36ec1548049235e0ff478480ed1dae037c23189e68b3300dc07c85db116620743d884a581660cc606f8f0881f307d419884a51d6a0eac01f85db0b3234dc3c08ef30dde35fc3a282a9012a112c29f88b3259e013c02a957501f2389a2ccc5991de61e06a6886ee8b330cc42bf87811dae4e0caba800b047e3c2465d85f10b7a129475a803f08861664a74929a8f031bbc19887812aea017c00584a51d6a00fca688ef31e12110c23183d523c622a23c0cd7f0e8b09a472687238c8e19da252c331299a3c641d881f51afe00dc1348e4d29a2191c92f86951de61a040059575055202542ea8051047e186429f8887094a1e32198c3310ddf39341348d7e8bc3110ca9b917e8b33110ca0943319e7216642ec94d11de61bbc391853f00760b446bf80950c8e178475a922b102620743f787d90662083c4608e270cee08fc00545e18c8e0b4401d853f29a23bcc1d785990bb207d42be857f0f021f3c44d820f0e8a389c94788c128ea3b5c19880190fe203e43cc800b00ae52542f08d368f03534477983af0fde1e3419888c11c4e129602f805509490cc61948331054e39a23a2c23f047a002c9f18d368e47191c391867700151c8e30882a91afd1bbe747826d1afd19de2ee86950cb114fe07a80f30a7d166e0058243047e34dcaba8f390b32166c168934f0dea17860af8f288b37054c6dd45998d3a1a6c29fce69271a3c6229dc5e7240d14a6a11820c83570a7438d876b0d7a06ac458873483571fcc3fc81aa89c7501406b95aa804718041f8400389c6000c28285750aee008c27180030a1e31aa08ec5eb0b3616640db87811c3a14a2001c0030bca008c2bb8575023a32ac00186a30ced0476271800303da0472294c53b0e96166208ec11d0d8d138e27185750ae215dc0118cb90a52141c36f80030cee14a41918bb1000514a6001943d09c615d42b88577004632e4284800324961a8ca1d417582f205d2271c5710aee008c637447d8272119e0f0816088670b943674403a03215620dcc4671449053e98787368047053c011800308061c1c363414f8046000c35b86a90372053c3c08789086613c428287450ae606a439e857519c2314c66f84e314d910ce011814f0f121e040dc80030d521adc3a0857303521cf42ba843319c2314c66f95ad0a8211f4271c5730aea0d2c1b58353155a461c615447d8e6e4c84a8c44338046000c353874d2495) (ReplayFast.packedGroup 6 0x117c1134b278ce611e258cd35723252b6e4a78c0913452b660f0819c8d5f1abc25b48438c56141c4214ad78c9a066256ac181149529b60f0939a84cb0dac132464984ca19245ea4a5f83c252920c8cca5033105f60098011032205f252eca5d059a0eba52eca5d206e0b0c8144a5d85820b3c84f4a5988b646fa51dcaf903562c5a51ac505243928961a993d0943b021cab54a0f8c121b7c71049918a4e1cb24c6c673192914fe816853e92ef1904321876691fb176c47e4921a9f6452c89a8455200908868e08220923b2ca42458b3692331f5408691d491fb00fc98c83c291a3193c1a248c78c121b7c1fc484d88a200e41e240b3812a02ca153c84d054d22d62438b26915b176ca0a48a58ce6544a450c0cd0b9d220609c86df0a1613aa3f8c1dd28d1001694f80048fab1ba4817453f8a7e42e2110c221251d1ed62f192208e7708fca0e4651a8be278a264c0a10ca2098225fc6ab09791266194838087db1a9c29284bc879b0b1c16682d120950ebe1d782c50596448a1d7d065057e41521abc3710d7a1cea16ec54d1eb9095633983ed08fd09362d985c30d9d08a6121942c837b0e340de8e89049a0e3c1bf41bd837a07141a582291b66065c12a81811af10956126825514ba0a5c1c98a59043e28e212ac255045236cc16582c11bd6519c7324265a81219241ab8a7084ab08a46d98f2d059e08a46d9834b049a0e3c0de81c5071a502c6bc4229849a08a40e78255248637aa12ac229039e09942a0838f049a0e449c28e65057e0d2c0de81c504aa0674a3b4265a86e3c92126c24d1cca099416b8db284cb0b7474482651e4a093473281bd038a04440c2819b075e37aca33947d1e590ebe1268e6528423c4c1328f2505ba3a240c280f5057a00ec08d923b11421264a308f2c85bb09341698e6484cb093473288ad04ca3cb41268e6528423c4c11481cf1af250dc6d98035242e1eec3ea87f105aa37aa132c24d1cca08a40e7838f07221aa444082ba849b09346f582292466073a126c2dd049a3a2412a8297071e0e441c9832b28e1095613382dc849b0ba411481cf0bce09341d78eeb08b24f82126cd7905ce37aca088e4904d2024c11481cf0bce36cc079803b057a0a5c0fb956f1a5e01141758f2d114a17643e7878d0456017c31f8ecf1dd60ffc22c83cc84530a5c1d58229282239246bc8039012609546d98265057a132473280f3097e0932264c26505aa08a2132c2551b6635e411481bd038a501c744819704ca060473294671e5a0b3c5324265a80e3a24a088e49065609546d98d79071e06f40e28e89032e132212ac22929620bb4114424da97634ba114cd790452093415e9406849b50447248deb04d2093445a8f24849b37aca088e4904d2176c01f82110fae206c1328edb0bca1ed4775422984ca37ac1268e65007e176c7448d79118e0b7415f826d04221f3c3f787df01260cac12a8229248a16ac7898eeb054e1a9c29280ef0979231e7928deb049a399415f826d116b1154a1942659bd609946bc42dda8223922132cf2d049a399416394111c9209a4468424d871e0e441268f2d04ca0af416893851b650996a108f13049a3cb41dd9419071e0e441c982dd270a0ad41598db30b86008413288b51c910b761dd9419118e0b74744826d11a350cc2288f00918f508478983bb2832176c6d980f5175e22b61698e88849b0eeca0c85db071e0e4435b8f2b0d5236cc15a8f1f05be2ebc744422b8fde07dc34e80f30f9a1e34115824c915300f4a35489b88ba344a427c57d268920fe189823a90774d0415d47f384fa4822272c4e507f11fc62ec94848f731dc40b3854d04911eae644926e8f2b1db49e84745846e08d42dd92de83570d640d5425d84ba0264a8446efa9262bd231ec40926c918ee31d92b7217918ee2238451216117fe228844b1dc117862e389768b37114401c83c526de02c22c4d58308bd14fe102902d224a0b14834451d8ba642fa263c5bb0b6618ba150c5bf0b6e18ba113c5c50b6e195a111c2012af908868ea91a084174d240cb41cf839e37541c8851d098e08846b18e9f006e0a846cd82231cae4ce4168820b1691088e14b8391058a088c1138b488543073c6ea8d63006e3a7c26382210a3a0a5c1c78391270a395c111822716920b1c75e8bb91575089e0fb82a1053a087c113891d1a9d088e1c88393167e0a745a042219ac60af40e78dd507260e3401b82210422505c6fa42218b36395c11080f31b3614fc2cd8e570a3a0cac1748e7284431f3c0e78dd5006e3a7c1c8822312420e4c5a0829703ee1e341108aba8447166c72b851d039e375414b83930542162473982e905d6366c1128ebd00763a7c45287cf0446246410f88fc84470a5c0fb83930f1a089c1118ab68b13162428e459b8b360b5c6cd459b87220af41058abb039e375414b8393071a166a105c1cf1baa0a5c1c9838d0416166e11f82910d2a3ada105c391071e507c75483b1039e375414b9419006e3a7c07a81f70726082c3e7878d044e2ada28ec51d052e0e3c1c984c7168514761c7839116be131e0e78dd5282251620e7d3f91cae231c6cd84c705ce39cc0e781bd038a358c0cb81810a3a1626195853fa82238e228ec297071e0e4451d44c98582060452f44c787260e3414792132415073e0e793f91cad073e2638297071e073c0de8393071a)) (q (ReplayFast.packedGroup 6 0x117420946bb803a005435d46f997723d0c7a046bba55a0232111c0d70cfa088a35cc1ff0cd63fa433cc23f201919ae0ff820104d2435c11f91128cd350c48024663a606023232bc5b90b8e172614686588b8b43bc857823d1f61086e0bd821a8b7f19e414245b7864a0c7c36540e78eee039a2c9c01703d204949de80ec8b1f05bc1bf819e8b1b005cab4443b8cfa10ea281c9dd13ae13cc4ec44d38482090c842448184ee0a42234cc911512153464543d18bf2175411f861a87732fe424a89f6876f1d743a78714876b1b7430743b3807a03d4a3783c28753011404643038efa039a115c0170e4a1ca43134227a00a452c0c1905c83b307640eb81d5140d086e10182010e560d220f3c5530e7106960d2836506c62aaa0d2cbff06d62992078cb2f14862c0ca268b34804f177432b401fa5ee065a00bc5b70b8a52e400f822b003e005c1d981e7004e03c41da894d11aa38ac1458979126e0314336821f04ea1fa43f287f5100a0c0c43d89810a06261a013c96d051a235200fc989002e089c46e401781b6005c11580f1064a0a6200bc1e7129a0ecc1d481e7002e007c06d808d117216fc11d80f10b92009c2db870d034a2ebc4b689370642087c15b821b127e3e347b582c71f01069600b801f01b6023445c80f1034a14444c343b39212244c115c22b01e10ea607880751172144c4be42a18efe3442127c77d07a1079e18e80f0834b23540ed81e719fe1df42c981a510ee25e432e848110ca24da115c51319bd089e078808b0a2622e20d2c0bf09164abca7c41898f061dfc14a40f181e226bc1db83b915b6257c4d886b50ed6269c2b9871909a606944cc8189049e26aa0d2c24f076e0a841d9846922ca11a415081e7135e26c41dc83b701e2257c35a89a71356151411588710e3215cc3b58adb09a621fc33586691192089c1d4858f054217242db86c7034911a64d581e7135e0a844d883b9076e03c44af86b5134e151411585730ed621c438c8adb09a621fc33586690b9216dc36383b508d216348b889af044e23241d4858f8d761ae43e68813077916361d983b522c5150e35d86b92551134e1c2838b19350a8607889af076e0ee40018adb12be26c435a876b134e1c6412789ab09a60a844cc44d3890206241c5893a85430ee41db86b5134e15140f3848b091223644d68c0d1259093e4be850f054108ae3ba858c834b0edc8bb40f1844e263c0d28b1901e106960d280f181e223c20d1c1a3233506964d581a515b226c407889af03ce150c4d385450456253c0d581af12820dec4b641a5931e15042af81a5168625f20d2c9b3135e26c43b5871b070e079c0d2422b935e26c43b5871b070e079c1da83b9181226cc0d2cadb1356269c4d18169031226640d288830cda24ec5d781af86a649d20d2c87910a6200c2c7858d25ea069423184d28313079c2408c6b184e24ec46c89ad2b12199c95340f1936205fc1db83b901e215045af854d134e4dfc29b81b70e96167a078c35f135e1dac38d81e715b603c4ad18737116e229c37c40f1857a03c40ec81d7135625b43c492ad12f903c6078899b13322b6c1af89af0ed6062449d8baf0fc626bc3b588bb1651062638d83870cda221444f8b2881e32b6c1af89af0ed61c6c5a48165070e0ea42408c6b184e24ec46c89ad03aa02f43338663035e1d24a6187c70fda200435d818b031248b413a904f012600d4078824f04564f22331c1e7076a0edc1dc91d313561bc442c84791366198c92b4adb935e0ed41dc8ada9a073f94aac4adb8daa1b5c56d4c0d981a1dbc1b4928b25664b22680c1d726450f461e8952096ff12245bf4cff91aa122c24a8979184e2622345c6670d1533f61bb8c9899ef0e7c8324cf3873e54e2677c76f2b26480ca7c4c0d851a25b24d9c5750ae626ca113c441169106261af818883cf13c460681e709e256b44d589a309e626bc4be919309e2089a66fc3b3076a1a5420741e799be268c67781e70a8226c467b8cfd19e533de67b8cfd135d089e1d983b518dd079e27888f103ce15842d0822699ef0c944b68369125933be4be8cf719de1bb427882a187660ed498182a099ef33bc67b8cfd89e626aa67bccdf134533d6402952699df33bcab989ae99df15046778cf389e20ecc1da89af135625f4192896d081e1044315808b135a46ec46c4cef935e0c94aab4ce184da4d3266fc4f11819330e3b883969973176c9154c0d876a0ee460642498152092265bc1c70ecd32c6207808c994b176ca134c9b975e24ea64cc16f0681325e15e86ce8c930b34165907684cb09943244c958ede540a637c62b081d22e645c897c98d70ed41db951098a7049c0cb4c2b8ad64f3a613c3b5076e2c9a1d7c3cd075d2f563b98bd48b234abc2c84bd5817e123433286152579267e186823a93370ed41dc85710aea15dc4cf899b0a0a30325dcd0cf04863fb25d7c96d0512464a5c6cf491f163d025bfc66525952d7e478855313552d262db85c50cbd2d0e1da83b9168304e428484e88b3b07b42ce45038dbe140ca594b2986be4f42150c2a1081d120633e83b5076e035c2404ad982e24dfa2a1c8f10a8626ac9b483b3076e2ca22a1cad902e2269c5a088d907660edc22f892d131e150c056849120392d064968ad902e2269c0b7895f07660edc5a0896d051a2ca25a0c3b3076e4b7449d828b1653) (q (ReplayFast.packedGroup 6 0x25722e3c1c5196d0b7610181ff064e0b743f54395851a078c97b950501da482c0e883950b96080c2e082010d1e178434b93570b8e1d541a487eb062a049c37581610332142427885411316259c4c281af12b1171e00a85cb0406171c0ff876706220c9c0938379083b06642af872c872b1dfc14e83230fd61d5400a841d0a2625ea132c39504c903360668a588fdb0d2c52e429f8896205a096c12d053d16e613d85b88fd7388c00a44e58c12139212ac0d504a91fa62eb91fe8a3b176c28e453b88b214ea3f1c0031b551f1e0018ea48f6f000c69447a180063c2a3cac0031e0d1e0e0018de28ec7000c6b8472980063b8a38dc0031df91b260018f0e8d7b000c76346b980063c0a33cc01704e2088c946466b8ee247d22e4c379275516e632587628a47090c8f7432f87121fda16ec75506210a762e3867684eb09a488c41e7844626944b589a925ba24aa0d3c0031c8505a60018e5e803b4e2c9068274802b088c1388015051e00742a08169279e1f1a0b4c169003a079c35e892b002a088c14e82dd048e069c3e342dd91ce154c4b1429d91d2154c4b841a78d7a05a400e829d0bc2079c364892b04461dc41cb88050fca1fe464392d312b64cb44764169803a150436486bd1256005411181fd0b72171c10082dd048e1c6c84585e10cb24d5c2e493c302c63fc419786770cd61fe44888905100a0e6a00ec5e11256148c00a81e7003a255c0b486c90d7a07f40d3859fa15609a480541a78ac2069a291c01503ce00744ab81690d921af42dc85c70402444432c85e126ae069e2af896312c2077ca4c401d8d921af4495822303fa16e42e38201048e007484591110cb2178422e868108823fc488386770cd6176c88985f926d645fa0b4c1e70d921af44958015044605a447488e70347091c38d8771144a068c991416982d2079c36486bd12560054111852312ae091c0b2932d0ffe1ff43fc87c50fd622c4aca8795119e25cc0d3859e8a4724ac11186bd1dee20143fc932d05bb079c4ae41a7819a467c2f04169802a24ac35e86c903ce0b7411188e911e6239c38c8247261a05a40d387ff0ffa1fe447b88030fd620142918c870cf2106445088ec85bb079c36486bd1256005411182dd12de25843b8824726550b760f386c90d7a24ac00a82230e32059c16e8957048e4cb43ff87fd0ff21f1440187eb116256542918795119e10644b988a10b3f321c4b442dd8d920b7435e429d8e52154c35c41e7853a1af43b8820304020d040db83430e961c5c0b7821b0d92079c39c88bb101e330a0f3c7710a82167c1cb8807113e079c394c8f30a8a23d20f3c73903ce1ae62a689b4853b005414e89490d9224ac00a822303fa171c0ff8677120a087c35c907e8d931af44958015040608041b483730f06326447446bd92560054101820112ea1af41a7836712ca326447c46bd9256088c0fe85c70402245c35e821f12aa0a744b28247211608fc33b91128d7b24ac0fe81ff04021aee83f90d704d23fa233cc7712af63bdc465466380063a02319c82f1c29172600a822304e20a3a286c6791fa90d6609b831086ab153416ec1d7293100562dc85c70b92005214ec20303fe08041a183410eaa1e8200ec22303fe0804123835d21ad005611182710526005400e88fa802b088c2e5820303fa16e42e381ff04020d5400a8359064a0c7c364815f02a63eec33b86b92aaa41fc84a90ad2056087c79a4015802a1ca4466891703ba1dbc16e8903053a0c6448042dd919a080c100821b19fa243c46f80a905b90a7611182030402091c880829d063e23fa1aac3550446080c0fe81ff040233f41a183410eaa070468183110a1a245c10f89548a1b088c3db8373043e23921acc69506b1007611185cb040607f42dc81ff126a0c9418f89330d92246c18c86bd123e087c86f90ef057e422200ac22304e200541499303131500563f1822304e20a4c00a801d06b223ec28693570bc1007611182710c660a4a00ac01d002a198a319c5b90b82487438993030c6514363f187890b8e19dc2f081f3243a1aec2ad854106b2243c46688df0ff6241c3b5850d12291f8e11181fd03fe08043db87e30fd20dcc1b78d0311c6087c18988e48fd31f8c4708371063e246a3f1c203040233f41aac31f06a91ede101820111f60dcc1ae890319fa237a394c9b70e5224c4101820106e60d744b18cfd11e91ca6498891111b607f42e3872911ea02a433b86b91fa91ca6111820303fa07fc1008cfd12c6091c86b908b043e081c4a983131285197610390ac86b307f40ff8cf286ab0d5448d893d06ba25121aac35506b20dbc4914355926a0d544b243038ef219943db935084472434394893904461f1c14487e30fd20c0c4ce893112e2076c32e81fd03fe488c34a9082860724e43e381ff04020a2433a828501761f8c3f481fd03fe1a54841830312d51fa649c87c70516235a3f1c9390f8e0a2c46b893904461f8c39489a88cbb197440589b70ee2564a3f1c48b132d1f1e2dc85c70cb11ee64d488ef0a8e2692394c9390b72171c2f087290cb110762e585b9083a1c52073c0bf01cd1e0e492897506ba255a3a4d21d05311ca611185cb0b72171c0ff85c104020a2414586750f0a4d5c14281bb0b3e156c35d8729124e234c475898312ce262c05483730f711ca63c2859f003a1704a2983f90d2a) (ReplayFast.packedGroup 6 0xd1c30e41f9924a26ec1678d610af615f448488f9299224944dd82cf1d0e03d434d83b10016174402882bd006a086471b81f90126247c3e4879911c2245248fc2f3014e15ec2bf863f041239fa10cc92513760b3c15e8219248639da10cc92513760b3ca688e7f012a00d400585d1057a49ac10c8915a426346210cc92500162384409857b0afa242447c94c9124a26ec1678e8701ea0ec415e878d03ee00341828277043123e63d18e55059e365a475c02104c51ed615b801327d11e8e15e87a305860b0415f88eb1b8a37f43da8e8c91d7565ca7847a385360af40e681bf11f2044416487a309a23a64379943502c11e8e47c82c501e6044414d82bd05e6029c2bc857b123e002ca6088e70f965334aba88eb1bd224544998d0f0b0e00bc02a88010f461eec7364933a99a37a4a438dd90ba60ecc0bf92c2926317b4a5e491fab3a044414d893291f30a6c47c891f29da24c4499d59911cd24c6ace94ec925f015403c80df1bc924b66878d4d05e6029c0e881bf0afe50ac22b83311bca03b46f08ebb1bb91ed63da8dfc91f3366449688f91ba61ed44dd492d924e24ae1548d60924f0af4acb4925857a472a491cde90986133a48fc2f329ba029a48dc2691b1523be164929280ff00bc03e807f11dd245e6f4944f1b19245626188fb1c0e4fd2489d4c91d9923e647c8e99057e39c2487c6030c6124263da8e8c920b01449aa49038d2a49ba47fcda3058a396a002c03d0009046e01e94b5023523ee26191f291f30b1c1668e5491ef037c3c044018af615f447394c911d236c2011c57d0afe100401148a98d361a744548de891c715f42bd8e5d29923ba2454d38d1b9d22669e98f04901f174c01e83c48fff22a48ed413d827a32ba342c5790afa16be2d78b328c232a9455084f31551161e10e94f30482343a28cce5d1cc2118c72d42f385e6531c17985790af61464a4e8aa48a3315e42bd94ea85e715040df81c705e6066228bc48b188910a601d954085e723ec179858729aa044421482a90d0a145c2f386110a3235f2342c54111c518462bd857f195a07440df93df1ae603b42458a28885323ec1798587069610a42a286111132203c9c5839f18a1184647d82f308521a542c385450c2215fc65a8cd90ef2122495c44298af615fc656861111f61ffc1798587199e1dbc34a8429199619943428899101e0e6c1cf8c4885e70bcc47c45878af2161c0938bf88b0f15e408894d50af633243ff85170cee191447f88f68a2f0aa428b85870a820aa447184591add23fe1038b2e8fff15ec47f8b9c818b077c27986d50ffd0076062866d003923fe47f8ba2920313cc66d48ff8af215145cf48fb838e15040df819c885315ec2bf8429195923e699d85e31d19145e28b8d7691ef378428b8de891e737bc0ab8d8c91e353b43898db688cb119498a48ef80aa014a471c1bf038e06642d681110551161e2bc88e30b0d23b64728ca9194e153454b48eb9cce0b146f748e99e460b446f448e7818637146c682c71b2d030e0618e71058a37f2472cc9d1521238ea5488e3089a11146b948e39dca114c6b748e180aa015c02948df8ba217546fe48dd8d361a74756938d1cb1236e1e583c9001e16c41fa48d9817e4cfa46bc2971d2208fc6e846bb9a061aea438d1cf0906218443894a08aaf1a5c2ab48d58ca6195414e44e9813a0564ab3413d891612346684119823204f427445df8bbe1c2c31b48d382f61caca4d83450992068435a40e581520392467c491119b153c96a48cb8e164d62464c1e711f522ee09a81609173157c0b888828c4f2ec438a8627116f177432c462980de320a312c6290c4a0a723fdc54d0ff522ae0bd872b277e12ec1a248a781524c42031c063033122163fc81989107078c0cc4879a15e0b2484a487781aa00a2432c36725a9214e0f081c1032d205ea0291c12b55202e24a81dd2561139e24690988233139c69e86e1056d00060008009023112b607a84ac8c3f079c48241fb838e07ea2c9c11f0b2518769f994ca8b47187c2d1861c900300bc03e46058c0a55fa3ffc8ab27b1005e00b8a1c8db3005c36c4175802e05d2105c01704151fe600b93488fef005cac74627802e189a196c01706591c7600b871c8873005c21c4083802e020a337c01719c5195e00b93b88c5b005c9dd45cd802e4ef224cc0172615018e00b806286eb005c3374355802e47a209dc017027504d600b81348283005c0a04029802e00a214ec0170b99091e0f692f2843718b4956420988b6529a0f3c7fd0cae080c3fc8209044609c40f38290841300541a5837904360dd44708935125e0d5449241e7802a079c14683808407088c3fc83150ffa0a74101821f0ffe1fdc045894a8407088c1388015073e0a443fc87fd03ce0bac174824704121264123820303fe0804400826921aa40e4a4b90da9003080c0ff8fc11fce525c7f742478446080c0fe81ff040241ec83e90271fa642241238035292d1ffe00a834b0446091c4a3895506f2086c1ba88e512a20d544a447fd844609c400a839f051d1fe61118271002a0e7c148828f0c27079c1c145478a8e184a3fbc1ff040207f42e5d0d91efe3db21cac08b2835079e0f38395051a00540a4832306fe1fac3ac80e914d9079e2f08015051a0e540a482dd06f2057c9e6815303c6172c0b881e68b9706642af81e783ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a43918e3e825b175c47740c392125304048c1bf05e6029c2bc81c70af6092a047c601082101fe03c8d1f246e350203ed38d1c6501e603c82bd258d01e603f815700fe01f4048834b080209440968dfd1b1a01e437687130016237c0618de500a203d467588a903ea3764912881310322054422888f111212b425586bf0c2e132c04741f585e6029c2bf94af18d2118c6f040c38dda0bcc05381d1037e15fc0618dd9081252bc6a68d0f1bca03b475d8de08187014407a8ceb115248944098819102a21144478889095a12ac35f861709963794047c76d0e320bcc2b78683256901e603e8401025a363407a8dfd115209441d888e700fe15ec2bf81f500f2103420480c3001637646f28dc900a2237c01e922503ee017c409878d0f9a1e3c0478639298a10fc6f04079825a343c6c6807d080237f4454825111ce024415e839f1c8a372403c81f7005e015c07a83b105e6029c3cf878f108a1e346c284ad083e46946f0407984a204b46c68d0f005e015c03c8de501be35320fac25107a601fc10c85790ebe4d2a096c07d025a01fc16894ed076607e40af82ff09e223c44738091057a07d42108d90825b09441e9807f043201f42bc875f1b8a00ec19883b30016237c096934b0dda057c17f824324c104b603e82f3014e0cc403f94af1df6362c12881d1037e15fc20482ff025a03b475d43b38af215f438984070a290cc603e8dc500760944473807f03f2176c198871302be0bfc1e1881d0f4e47ac03e8091057a08f42108e30866301f40fc8dc500fe002c912881d0f4e0cc40af8d408663094403e8dc50076536a128c07f0afa15fc1288331251e008c5db800d05fe0ecc0fa81f8876715f42bf83b284a301f420083b100fe15f42bf8dfd115237742678d8d00462edc07a800b1a1e237c12088e1005e094440988bd1bb20ece57783fb0b6217d2128c1f70f1a023c02881f7234e1f343c68b9504a209c49c78dcc866301f46d182d11dbd0bfe03e8d4105a2342a0fcc07d1d820b446cf412d825a36b203fc07f01220bcc05381cd037e53740b041f580620f449d6407f83ea01fc03e857f02a6239c6c694ed27060cc46d18d9100be17ec0fc8d9f007e0f749d641f9a9da0bcc44d80a683eb054c03f8db700fa15fc20094ed09864e0c6d1407f843201f42bf88e903ea01fc9c181f909863b7c1688ddc83f315e42be857f1956330463b812d0916022c513407f83ea01f43a8875f0e2a01fc342412d80fa04b20fac07d1e620b446f7412d9e220b446f240c381220af4210407f8ea201f43af87150186024415e807f0842003203fc75100fa1d7c38a800b012208fc6fe8def073e1bd46f7809106960bcc2bc857d22f2313c66987c125a901f604882bd299a1f2c096807d03ea07e42ef800b2aea014417f8de91bde376401e85d30786204c40e88150f1e1e9c44488fb1bba01fc65d85b10b7618dc37686170d02497a03fc58700fe343a17fc931012107e63d1809100fa24c46e741f580fa024417980a729ba1f2c3d182bd039a06fc2f586cf0d52373c379816080fb01f41d9809105e6029ca6e87cb0f460af42f586cf0d520bfc733407d8766249caba800b025a00ec0fa82f3014e53342bd857f041216b40fc8d1f1d5a3a8c47083b101ea02543c8807c87a3485403e43b38bca07e43d183b31cb21aa464b43b381220bcc05387cb124e002caba823f0baa0144a6e94cd0f460af436585eb115e1bb4367861b0d52221c7318e6711fe1e3c47d41f9924e55d4005823f0baa0144096803b057a0f0c47e881511120f4430c86ed0d024df43d18d5d04d2242c719412d81220bcc05394dd0f460af4a7685df1b2d0246096809103f20af41d98da909a10ece1798ce8825b249c048c1f905e6029c0488dfd1d320b2c6e2822f02a6350409688fd286e3b02117c26d1b1504b604881f91bfa3a6411782cb1b8a1e8c73882bd0eb2071c11e812d1c6108be16582a91b1502460fc80911ba60b446cc94e1012207e46e982d11b32054c117433180ca5242117c22f01220ecc0e8857d037e34641ec8e77066239ec6b08e8301da130c06f8a2687b302440fc8dd305a236641d98d192a6220743d381f91ba61e8c72a82bd0eb2071c03e812d1c1101f60188055047a01f21d9c1f91ba60b44495409183f21e8c16682cf1b9e371c0fc82cd076637641678d8d0f46373c25088130f1e0f646e48603060a49b404844a1aa62537a1ecc1f9059a0b3c479822f0afe02449c188fb1bb9024616681f91a1e0244117412d860a4964902938481230b341d98dd900660b3c3d18dcf19d61a6c10c85790afa15bc6a688f32a62204c40e88190f1e21143d3885b125e133c6e4892300ae13ec18289a1182a12ac1ec8cc1012201e436b80f7025a02fc0ee944487670b341678d8d1a9a054c49682a8845f07e410c8de91e460b34743421989425334a6a840083f31e8c0fc8219299a4e34738421983f21e8c15e82191ce21bcc68b8925001655d411792431cb108be12088e112121e8c6cb802f289222f210cc21903f20af4492800b13764d6c6c58181057a3c8c9218ec10ba60eca10cc1f912120af47438d991d320ec407a86a9119608646b094d11cfe02544848d9903f23a643798d19005e1aa415e800b2aea0144470824103ee1e643ee822f05fa1ed210cc1f91d3217b415e8759038e) (ReplayFast.packedGroup 6 0x29c2bd805d00a6396c10488e300b2531402888951c0901768de878f0afe008c005938301ce0bcc053857d0af60a6ca648ecd0412238c02c94c500a2225470f405981ce15f42bd88e31c2a14642318912800f109c00383da80a704b403b400d80ee175c006405180fa391a005c2f3014e4694005400d80f24a72005c023001a52ec06180e700ee00f400581f507aa204c3c783bb004601e402894c51bba2edc6f780531bfa073407a811b02fe16b40c08dd305d64b0a029c077007a002c0fa83d51032223c03c88a92929014667580e700ee00f400581f507aa205441e8819111e204c8de878f0ba601440df807900a655d42318dfd07b622a4003800900ba0164a4a951f0d86109408d8615192a125a061c0e700ee00f400581f507aa20743df88130f1e01440df8079047e014c231800107b5003600581bf0186378411f957503a2002c0068077007a07d41ea88130fde0eec0118079286616b413682691cfe39043238b2511823974194931283eb01dc0738451088603046b741d185e6029c2bd857f04123bea0dfc077007a0bcc05385790af606fc0e8800b07aa11042b141d1837e01dc01e83bf01ce008c2bc857f08822c8c0fa840d0c56074422080e7004615e42be857f0116140c4e988b483eb039c2bc857f2a65074603b80e708a235f20dfc1bf03ea06fc0e8807700f2002c2e980c31bfa533494e8de883eb008c777881d0f7e074403b803d022201e46fe94cd122d06fe01181f51dde01dc0e8881d0f7e06fc6f4938d043107d60e88815111201dc011800b00a2494437a815f004652ec6f741d180f222b403b41bf80ee00f403c82f3014e15e42bd8df923b1039e073802302be3c12073c1bf01ce130c77f8077299a53549c68f111cc204b46d641cd80165334aba81d11bd106fe6b981bf0016014c03b85d3004600e415483c31032223c0e881cd197616c46f292d90de60b547888d8f1cc10736005805303a207346ee41d180ee01e411f88ac839b002c03b85d300720f0c40c888f055213c401180790ea21d7c37987151dbe1bd46c78bfd05aa396a0dfc0230afe4e0c76440e7837e039c17980a7234a3b920dfc57d0afe32aa073c46b037e073401185790afa07446728c85011628cc01180750af215f418f80e718a907462bc857d22f2008c04585790afa46440ee802300ea0bcc2be8cc50eea16420e6c0790afa2fd20dfc07707a613c41dd802300f215e42be832317c6300404589f9037e31bc601407780460bcc053956100ed030617991a5014d01de06080771d61071e5f384f317c506fe011807505e6071a060c0c109e23b0446e802300ea01e417987510af215f43af857f037e002c38a85d10dea1b046698cb322f222740458889232224140e3c0bf101506fe753857f00464e0c17980a71d3a06fc23191a51d4506fe01180790af215f42bf8bef195632bc63484f306461f02060c1cd004603040a98d9e818301e40e680771d6215f417980a7299a3ab42bf802301824e0c74e84c317ea04442bc81bf038e15ec175824a818307347588023001655d406086f30d0a08fc6ec40c1839a002c0289575004601e437684290de6376203bc15f0047030c0608023039a3762011c0c301823534687807705e6029c2bc81bf038e15ec0ab81d10016008c6ee805703f2175c6fe9599049507460ab8d8d07760942060c07700f20bcc05382e1018207440fa800b04863944a0941f582ae176c01181f500ae07e60fc82ff81be11441e041d180ee03040ab8d4729ae176c03c9278818301dc17081cd1ace15fc2bd82f3014e082475181d1037e3a9c07680df0182002c01194891d3903062ea80c085c30b840e68d1e85c3341c03c81d1037e0b8440e87d9194a2efc134826d1a2a3464323839f0cee002ca79827701da0a3a170c2f3014e32e48d28d2684a301e46ec85d3253a37a4a66938d1bfa08660968dce83f336b403c929d1dfe53349c68f11025a3982060c0c300f2347c6ec88e12a5901fe263865a80ef01fc03b80c11d6207361798f0d014d03067828d33018637bc03c83bb0bb610441e98ed32a56037c6be4077818637bc6998077001615e42bf8f05086607440df80ec80ef01e42bc857f00a2238412187310baa01dc3e880db11121864340889880ff030403f8d41039a030c68780790dda1c2c005957503f201447018429007e342c1288d1e839b07340df953505fd01fe0e681bf02c21adca6a8d2d0d36086403f825185e650dc053407f8186343c68f803f00fd086617980a70af215ec170825083f3030c00585872ae903060fc80c104320bfe03c8bfd04a301e42bc857d045f2fe42798bf484330bcc05385790af60b842f9420f8822180431740c186461bb403c80c10e1618ac10c803104a208bc2ec82ff11ba1b0445187d9041e08f49758ae085ff1bb4385862b045e17640188079275a22b49a6923710321a6434e869b111e1b140f3862505fe0e7c1988ce104ce191c6ac42ff80f20bfc198836917b10cc6743938d1ca90bfe17980a7039a06fc9848382845f01e476088ad269a08f41178e311d32246c1cf84811ca5094617980a7286e17ca10cc0c300f237f44548d231b1a54f44968dd881831bb40618079039a1d440df875f00161c5402880c10b0e086496b94f0843300c470141f980f215e42be917906462f820fac079269a)) (q (ReplayFast.packedGroup 6 0x4cdc58047d585aa1f5225fcc23192212fc61d493387e20fcc498c5b1288d050e1c881430dd2014c19f8058920b2bfc5848b11147e15442f7425f920a097c12885c302721baa497c33f0b8d24b6118802892570d3c1b48a7686b70d9c1b9835b183d249e03987f8924b249461d835d183524961b4834f184520e6a47836910723242491c1f5020e0bea48fc36106da0dbc53f491b8c86197a405cc2f187630dc6168c1b101630d248bc00d08d12456616824f18c1244e18a837e9217012496648f7870623dc1c04909813a098a482c337236e1baa47fc2d305d2043a43ec38f00b201e603c887c83971d840e584ec91fb1c941a448fba71e1d7ca0880c700a523e63fb871491ef0b4c1a448f38886406a478c5e505c21962470c64f11c123be395940c91d30b8439648e7a71e191c63a835091cb07d491c48e3800e0fe2470c33904bd237e0fc926491bb05740ab8198885f10bc8df48cb91721cb2462c00707ed22f601080d8915f01b411a48ad8eaa0cd418848a98dce0162451c50908f922761c980590dd21f3244dc67504e2088c1c9877f0fee016244cc05901821b9c11d4897861a016208cc1a1023115262a48a10911f190c43ec7250539213e42786e5053921e63b587fa90e327145028a2b289a28c241ec3e50c1d20ee51485451461202e2a788708fff003493a47ef9552334ca268cda85630ac41a4872b096d1f361c983b324211f2650f848914551f060fc87b581ce49923d4c3b307e91b9e37386e305391e9e13882230726096419b813500a51e8e36c81750a791e6637f870700b11e4637580588f1b191c14e4767820e46523afc337013a30ca388c7030e2201623adc4dd0dd51d660f081968ea300e431b4685a01a3f1c3428ffe8e4702bc05689c08e3f02a453c412382461732361cf8321c2437481d86c321dd1c2e38590d68e1f0b8432f470ba086444c88385f90d0910867e38fff201e10847fd46f38c16267a362d10d088e442a361c03308011b0611d87f90276014a35fcae706de2c5a31cc6bf0c7229e235fc36906ce2a3a359c5130dd51aae8fd85628d371a6c1b4836715551a6e628837314f50ee61dc8bfa8d0b00f431b4683a5c60d9c1b48a488c9b1a04a2a44cfaa621bd426788148b5b16b48a7463986e630ea31bc5d325e118be0ac86298292014a312c5d326d6213230ec2d1201d056e02a85f928b5052e0a5815b00a5186e801900108c640120a7c1670e32053a030c06128ad18163d491ec8bf7070c0e4810e8bdb17b44f145378db214da2f6c5ed16f117d63ad853c8be7160c54445ed89162e022efc5d9007652fa059c0370165071e0e38bfc816b00d4a4580b48b5b0b4482e45ab85a2456a2d1c107056d14ce29985c68b230cfc13145878a6a10fa2bfc9cf09162c2a2bed3e7140515ee2458cd48af31b6429e422b871e08ac02c456f96ba292c5a6944d16b103165c28b8716fa2db40628b808aaf160c234451997d22f7c2448be68a072e145be84f3170113ee2a98545150d13a60bb84d182e600a2267c8890b45132e04f843c897f0d3c99b44ad83c612aea82816089430e4409b8052892f526c35944859f62037c8a7446b83d2032c0294433875e21e48154429a6ca19340b044278cf20a12212c277099101b6036806900a5108607982c90ffd107e019845111ed10462ed871e875b12141d6440d8bae4a82200c86f246a383a1eec09d00a50f660f2816f06ee065a1eac5dd0fcd0f462f28bb1049a1a8c35283310cb109ce374814304e6246401485cd02ee014a003c0070c510ece003860486a3001c2744063800e018a198c0070aad0bce00395a685c3001c4bb42a9800e12fa152c00714d90976003923c84a3001c12e424b800e20ea10cc0072b410826003887c83f3001c35541f5800e566a0e9c0072b0107460039570839b001c6ad4145800e05120dfc0071189046e0038c12820f001c9a040fd800e4e6a073c007020d030e00393428183001c93440a7800e46d2048c0070e1d01f600391cc80f3001c8fe4077800e471a02ec00701f90166003876680a7001c0e9405183ae0d4444b9286808747049b04023800e18a41fa400d95662392003c00d000d002e2d38426800f002c011800729763632005c00700160aa403b80e708a200e403c85db00860f1440e87d9177e09a43918d94808701dc073800b08a201e4a19826904da001c00582a905e6029ca6e87231c6d00360a980228017001c6a3800b12123532005c00701ce01dc01182f3014e15ec2bf85db041233a46b79383088635ac725846310261e3c8de94c51c2a354c44a8d58800f030403b80e7000e11442218d6e800f01e403b803d000e03d4a3583be800f003417980a7000e46940284007801a014c00580770046010c791938d1ce2001c409917f1dde37f2003c0f301ce00342bf802300164e0c76f846300f21e3c3f791bd298a001c71880590549010e00680530afe008c005938301ce533476684630086204c3c791bd000e017403e8e62800f16ac2d4800680875334006805300ee0444011917f1bd2010c79e809080fb03cc2bf802300164e0c76680e700f21e3c3f794c5054a387c02cc2fd257d014e073807708860304028c1d1299a3ba2006c0e700ee003402884430182014c471405180ee175c01e83c3102646f43c7857f0046002c9c180e705e6) (ReplayFast.packedGroup 6 0x42aa3f5c5e502411ee61c7941106b618ee6e88d5f04d238d2313c1750995184e31d89831fad106e07580b1002a02040438153041508964ab8921037904de17d939f057502c614680b08237154c54240b18162046c1918612823704dc05886950caa194c3fb81e90efe0a2c191831d07060dfc1c7816f115e189c20d95050d1e089408d887d11f2183c285851307e5189e19187f703d2057c0a4862711f223ec924476f87c238aa30fcb070ede4a122ffd1d1289a333a2f0d2f71105170617494ef08ba12b406684132416541497b83810e22046c45c923107f112b61bc8395a3f6159a112c2eb07a104de05881370bce0e542f0946506ea246c90595050e2214fa09bc0b1125207a4a2185e10efe1a5414584ad0d1e482ca8292f7044a23ec29f83230e0604dc1bf86ab11b914fe0f481610b26538a256c0b10bc2021c4a481e901d20c8c0a4940700a5113e0458513082d04de2b684f101e204dc7c38f7b08a6113c76242ffa5ee482c90c88e28407114c222844f202104de1a58943187e1ffc64f40b1851a080c09b85ff01621a5497b828b0d2e0bfc4a083150c3e0dfc45681ff280a164c209845d11050bfe2ff81e901621a5c14592f70d1e080c09b83910caa1a541a5891312824d5c18a812106fe22b419a81ff280a164c0b0888309e2150422e95a5095a24e4103897f165614fc5f98a9505fe3f8a256caff24ea2c42101c0b10bfe1a54256865303d2482c97b828b0d2e22bc101861f021e1174441890d0b25043e0f480ed01924864a8585bd0b82043a30fc1e901da032490c92f7241614ac22e88830b26049c3f542038516194c0f480ed18ea031c34b921925ee541434793030caa0d2c1c1838111ee1d5439595830ace117c10183fb21f1080e20a860f09e221f430f820312221ee493a44ad8bfe194c0f480b10d2a482ca8292f701da0a2c63a88af095a117448593cf110605844a184f112d50b7666a82dd199112b634a80b10bfe244c3aa81e924164bdc14588af01da03240638697243254143478653095a16f42e0860f021e0fcc1c1838123f60ba42c481610a0a159a256c9130eaa07a434b921925ee5414905868f0caa194c011892b053a21f410c84ad0701244e32986970d1e1954495920b00b20a2c0f480ed18ea4bdc42788f7095b164c9ab8515095917fe14680b10bfe245c09b8391288607a41458225115a244a48bc5ff026e0e440f4828b066223ec18a83091c3517fea3294430bc202c434a85ff03d21a3c90580ed24321a5c064950b0bce253c48d85090f2117fea3294430bc207a4058868f2416541497b921905161a5c011823711f64c044bd87550c86043c1c085ff23f630aa087c1e901da4bdca8285931106013419382d30b9a4e7c4c8810e8bff02c434a81e906960e0c1c091fb05d215a40b084f10bfe245c7bd497ba416016437581e901da4bdca82832711ee0ba423e804d09b223fc2e64941862a0e0a49ecbb91e99232e88b8269218917fe7158b092a6624f2295c4130766542a16ec5450a9a2a9212fc8cb0701089690492f700d904860fa86c681630a3407580e9010e02c409b84a112920c5416e40b1811624ac0458087259a0484146808b016208941c7838126ae14544c54225851a021c4a481cf81d203ac31440b182420a3404389490882020407480eb05161a5406d8139236e23ec1c794071bea073c1c082bd02fe049c442822508b600e44c0802901de0f1440e87bf0f62044c05880951b4904862f0808b26ca021c04080eb0d2e1a3c14681210c8a510c32f85b504be38843758e2b294e47ec1c0837f024e3c54442852b02be262c198425f81164d94090828d010e252404080e901d604e48db838f280e0e04093888502be1d849e6942f09d506f6584894117810486450828b0102022c04380e901d61a5c347828d04be0cb4a2189491302014c0148761280e073c09082250bfe057c9db93cd037a31744bd8c64931745e40de4989843256a414e425fa822191c47080592886197c2da825e877b174c8c783bc8fdf1fbc62746e58dca183a4c3c29d130b1b9441e49838c763f624c0c0a30ff205dc1c0497d843e00724bdc4f318c125e62b3858892ef0e3c02946c392e625d412086c292eb44ec8b09121264a418a4b9cfb11f4a3d7c9928f9a92e340ec09690dc92df48cc7d88fa504260b547af896d825a3e6a4b5c0f109f73dec234c46909f64904547496980de04e41fc496791420fe24b2c5d502b5258697b920b12c203b24b1cc7523e1253ea82832703d205844a780ec92c3001c94885bb07f1257e130809d236d256e01f895a893f2134228849e92bb00fc2fc895b847e18da4acc5d51289255e31c816f12492516018894487372c2c56e8aff16220e6c58b415b8482056a4aac1e9115d254e8408f7492a3111c24d494f824201242e6494d840202040a4805304a20274268450d8a1a3fa24a5c23f1fa92526040862d128f13a41c042ff80ae174c17f439b990e48341cd49458486496a0a5c261013a052a42ec5db047a4ff224dc4630936217470a490d8406243204bc63f012d250e1c1838105a623ba04bc09708c646e4a624941843e303a495c203120d0d6e1ad892b14e20d7453f493f80ae0154871493d95fe4cdc588493b95fe093c588493997ce49d45eb493795ce2bfc5888b0b15ba0d8451049359642))) (q (q (ReplayFast.packedGroup 6 0x438209dc6ed057a0b54386897312ea04ec120815b0c6e174489e413b877a4382094c017246652ec091c695061d030e1458017246652ec34a8413280a17a410a9263001e510c32f80c30c8a1f544b340cda982005a061c017246652ec34a8413082e482c34b9263001e17a4a2194650cbe191417088a1118e1d6a058d1412226453424d914481073e9c7d58fa909363e42012d5391619005e04180b1051a005c01292f72a0a005431c89252aee078c99780fd0252048a012c0b1051a020c00b80150c721634abb4017810607ec32a8695051602c434080db002e116406180cd004a4e3a066d565161a1b14a0285ff048620f2061c1fb002e020c32a83ce802f07a414580b10d2a005c0fd80c308be132404193cf25ee2c3436294051c56186c32a8653002a03b445780c70dce162419885311812033418e934a819b114c18e9178818702c434a801725ee186c04181fb0caa194c22086970d1e0a2c14680150d02036c2a0845b019a030c09d8145271e4c9c63a801901da08d40f881e30dce0e520a2c5872aca17fc2e9883d128a22e209dc0db2a7210c41228c75073607c407640c3802a5014a9c8aff15ba2c2c58b87710cda06c457c80c311aa0ecc38b932303be075c5889357147d005e058861b03f6194c22086970d2a0a2c34080db01d603a400b8e2b028a117c264841b02964c149ed80c1010e04ea0a5c5872aca1aec2fc895b1faa1d4417f815f08a505160fd845b01621a5400b80e901d6186c32984410d2e1a3c14580150d02036c0a2843100ca4c149ed80c1061614bc029414582964e3c993895f013a0084061814524ca4f343ac86b50acd10c62c395650d7625742ff40178516501403380eb010607ec34a80b1051a1e8c9e7845f0992559435d841b0f52005c3fb823f214e155c16e4017816207ec22f80e90c36005421880168f5300540ce819f00821fe23d1c0b103f6194c04180eb01d21a3c06680670c361a5c3d49317002a1e8c297c0870a5d1e8e8db94a28beb0f941f387a2865b05d429c4311838a17d2041c1fb0ca61a5414580b1051a005434080db065a116422e8083062250140458963121924468558fad04864572486c69b2aca17fc41e8959117340041349108907b3d243dcc2691f2117fe8458fd5214e428c4a890a485bb0b74aaf85ff0d3d187e7ef826b2121164e13682671fed0c46058828d03f60054196845d01061ee49e784590caa194c34b868f0d2a0a2c30f86e70662022c97b950511720c44307883d0b260fec3628453063a16ba30fc01508ba020c34d845908ba0054041808b25ee22e4a9c861f082a13c4078461f8b7a0fec30f86c711c70c8c5d848b9802a0a742bc80c3264e0d6c362841b0fef0b74341d3af1485187e00a88f9129d164e19d93268b0f3ffc8508269220d0cb614586950116104ca0280b1051a00542c393cf0106105c278832c8b0f0a2c34a808b082650140fd86970d1e02c414685870c1220f430f87f70b261a0a3fbc0cd280a1b14993896123f607c498d461f8d2e1a5404584132416161c1d987170516501420b84f103f602c414695390c3e164c35fd3030acd164e97b80150b264cba30fc5410ab6157c30f8a3d2a99187e30f932324ea2cea30fc61f1609161e34a808b061f104c3148416827716f400a84c9027605e4218805324620c3c1a0413b8276161c029452f8b7a05e4297802902e648c231dc91f14c20da4535461ba82218ea17fc6bb2aa61fdc8568fd5214e174c2c1849e83f7186c98080b10c3607ec97b84450bce0a3432f82ff0c8e190c1a3835a888b00540f18083286e065a17fc61b0bce197c323944303f61a5414580b105fe1b14705920885ff1afc1c886970c36179c32f82e10dd202c432381fb25ee190c1a3864528861a54145828d002a0bfc20a88e3279e15e422288b891c750dc997850f0ad90bfe0f482fe91732b7c5808afb163e4b74590461b9172510c35f81fb0d2a0a2c058828d25ee07a425083152436031c064950f271e4ea490486c52aee2c2430d861290731a542098417288618a60f486288d8b54e4aa390d904d62ee235fc8e3260207a41459443046e238c0fd869501620a3490592f7243603b401180c7271e4ea435d81bd0c261afc193861b18a618e230dd5390d8a186c58546bf83f6486c34a828b01620a344948323107224dc35f953304d2401241cd53910723e1a471c1fb24165194a2181fb0d2e1a54058828d002a22e42f3865f05c2238c3758509129d238e0f486df0a260bfc20a48b9a88607a40fd8695082e104c314c50905fd189e19e81090575167e1a381730b460d0a20dc59f22210cb607882258d3654e20fdc629083603a407586970d1e0a2c058828d28861ee49828225094207ec07480eb0162022c043828b02be25349e6917908a50896a21808b065a0a2c98280b1051a106c3dc9365010e03a4075801502be05244a693cd087215a4112432d81620a3420d87b9010e020407480eb002a189a112c0150d760cb411280528c53510c04580b1002a03ac0748081010e0a3420d87b90c4e0a2c982831d26ca05244a6805308721aec2b582248c4f1914313862882f305e40bb872c8fff44d4899910712a244c2229cfbb08a63fd41338fdc88a709ac136908e888b114c36290052006111480546c584d21b123fbc23f2ac5114e7ea90a708a6) (ReplayFast.packedGroup 6 0x8ae34a8017000208ac132429796ba0dac525427397460d945aa42658646097e5c38365169d08ae00b834b05160004045844f0a261054919831d280a07147c3832301d60854132858311a61afc7bd40eb8116005c1a580ea818b03146954215a91a2eaa0fdc7770ee22eb20e2cf7909a643ec11e90ca837b07142e3816f11d1052e97b93c2828b2e1c1b58a4e8277179c22c865e82170d941b18a5681d74bdc22240c58a820d2c52988ab221d02d65a38b93226e4b0200bc001158e1a5408581bd051a0a2c0008017043a501471580c4802f02d400b9539246603ac963410b8d2a042a091c777072d030e5d080c3173d042e05a81bd002e0a2c09184f10216104c919953911ae07a40ab930302760c541829233002e0a34145800125ee065c03692090b6216f436684330add04ee91988d72a724bdc4aa410b8516005c05a8123280a0feca9c80eb042a16c431440ebaa72084c16a82ef029625bc0a2824112e243ba05ac69502be02d2062cb8516da2d145bc8777258248341cb40b581d638ac0de801700020a3414580db279a022c05a9213062a04ea05ac13b1a7a140c8a490e9201252040a983050882417c88f8b6d170203145c380f3289a02d2075c15f00ce0a2ca0280eb037a005c00088c9051a4f3408583272426022c043839121d209cc281410ba976022c9e6828b280a03a407581bd002e000446488d721d2140c0a48153236e10e408593170b7a182492580e70979042e45083eb013e195c084810b05f6492c35184b0837b005c146828b00020c7449481bd0e26144c285815f03f65014a9c921b126506f6494831d00020a3414581bd0456097c31581fb0c4218ac0f4921b2a1e03b212fc017051a0a2c00081232a7250140fd422b83d2084c25541bd863a0c8c0a492130d2a0a2c04580e9125207a400b800111920a3446b843900a606f40fdce2b027506f6045877f131a283c02c871505c21a943968179034705cc32b413b96da2d145b08b8112fa2de2091c417082a48cca029538821f1fe44a340cd949e49045c040c1852e0302061c4f3173502c61278b6c810703f41bf40178002005c5bd40478efe1a44380822a802f022c00b800111920a34145804708ba0f1c97b950503d203b447d85cd0a7e142446e838307020b4c15888fe808f005c2f3869501160a34a2194651236197ca3d8645114207a498192a5003a142440f92f7002623dc63385631105007620a896902c1005e146828b0d2a1a5c00b940707060dfc0f1816f0116105c2099405000e144c193814d0fc222b429540178116005c0918695082618243b785bd051a1a3c34b828b280a0074329841705a60ba4a6092f72a0a482c9d9833111c2097c981825d021e250c25680c70b11007620b84f105d25304a7785070e0617042f0838123f60b747bd80f0802f022c41c4001802e52ec97b926300220a2c9c7828d0bd20854023800106964cbc06140018002005c931800f051608d42f483150429000634a8017297648cc066800124c60044145938f0bd20854023800f03fa1a0406d82d505de04ec2208653037a0a740d183f7003a4f3c22d80b10106108449f95430ffd068e00080172976482ca82869724c6003c347821924360fd200ec0170bd20854066926300220a2c9c794bb25ee0b541a081a3003a000428a41a3802e52ec0669263008e4bdc9978001051a0a2c9e68c8118f630c45e18a851842154c0d141bd802e17a410a82ef05aa1a54a5d9233019a498c02392f7265e541414682bd0d1e07a40b084f1029607ec37284d70a0a03c40de896e83f7005c9199263008e1a5406694bb0bd2085416a82ef003a54140a581e902c2486c2f8813b08820004008828b271e0af4009800f0d02036c1f98515279e116c2ad84b9010610840de87510ffd052e89d814b20c506f60a285d30482439c94e903a8277005c2f48215062a007409d8697002e52ec90585e90cbe0b843229465288648cc0669263008e4bdc99780010dd614142b681fa8277000400b92630bd2197c3229233019a011c9e682e2803b007432984410dda1a5400b94bb2466033434b85e9042a0af49318047005607f434080db05aa0bbc4b9897511f206f434c813b0bf24384a9e90ee837b1a5400b85e90d2e07f400e8653042a0bbc47c80cd24c652ec2209233008e00ac34080db11aa17c409d401d802e52ec06692f724c60044145938f0bd2085400994650cbe0c5c3218645068e228415d86ed0d2a005ca5d923324c6011c97b932f0002482c146828b0bd2085415e868f05de1c449e682ff18b22f0461681bd003a318217fc2ff2a66241217fc97512e61b0c12080af1fd10b8eab681fb9242316a0d8c5d102b504a68b591672029000600b9263008e52ec97b800106964cbc1458011271e0a342f4821501870d6c16a83408003005c93180472976033414592330d2a104ca02841700224e3c2f4802b0d02036c0618441025216f42f8851300021c2c34281b122763ebc83190ed07560154a8e93790f3e175c171916101e6385c89041b18c6e3e94870815b0ba21b1c89e4001802e498c02385e9042a1a5491980cd000244ec83182d505de052e890812d22c1000600b9263005648cca5d828b0d2a104ca0280cd028a030c22085d3078a20743df80470bd2085415e80db05de25bc12083c1000240ea0a2cfa50482)) (q (ReplayFast.packedGroup 6 0x40c2453d2bf2342103a2c8c09d0b210cee327833b11d6092a377c8750dde2ff23d1c679051d02fe5bd8c3118b6283464080bf18d10d9e02a85f9114d07ee1b381fa86d327ac0558a5486cf0d9c62b837314f90d9e1b48367156903960ee80e48e3f1c7c96a87a2907320e456048fb95fe2c5c58889cf158233bc585421982720862039c13500e523ce13591ec87bb02641ee4117a0ba429c89a8117228d23a605489d491c323bc26486b48ca3194454047238026237a31cc4dd0edd051631c81448ca31c8c32848d7871a0f42115c361157208ac55f471f8e3e280a46ac82d0ac50d8e2488ac284bf0d8c12f457d8afa30da464c09b00a522e61f2888f042922a655c88a915e9213e0fc821c86c3213c583836115e922d652680ab13c110de9cc949b086d183e307887c91572e3c5c4848b13c9213e1b7836915c90e56427839491530dcc51c48a7a4ba1862154c81f00260aa2450c1f9096d220e5068c7b091631a2279d395091613cc655484f93a622d44ec483d89162fe241cc9cf015228fa075c0c101d507c60f89550906f041415b40bf817e4c7a410c2f70d9515fe2bf8b108fff4e4c9e9422f845e2ff2073c0e700a513969c984e48fdb479499987dd015a4db23e9c67d0fa51f8658487db939e124458847d581be273a3e9c0d705091e8e50980a915111e0613b874506260a3a3a2c2770e891dbe02c83b30dd51d6e13c80528d130a3c14c80cb0509023e047926e841f083c31a42bb820a0aea1cbc397251d11be344883708dd1d4e3b687fa898f0a24a024027898e009a3a8c36517611c1613d950c8dfb00044f94291871a0a42318c7050dfa23c2300c6010c6114fe29f88b68e871dfc14c42b9820a0ae238ec71d08f113467e98181204d0d0e1a1834504b21342171c1a505c62f621b1c36318760dc453c45038e8631ea148c393051f0a4414744e7a4a647021b2c5c309cd080e1018503183a31421b1c36506c62a3a3a1cd2b18610d365e8834d17d517864a58fe8858b4474162905c842350cc10887d31d8a40f405b809522d208fc87845ad859a548a224c5ad214d080e6148502825304a410184490bc1145e50285171895152e2a58aa48e4b0ce41c0470b9f8e111c82d4701a07e41c411f90308c2708fc8ae429180020a42298c531059a0afc8924531a1720b0c84b4355820a0d52219c7ed08650dd61ba85310c251b3605a81968d871a6c5d18b7106d6294235fc9d5166a2c0c4678b2e8a631afc80b42118a62084235fcec5047e111c8b446a3a4e24702224c45508911a4661982848a3f059c28f468589162dba336d2110b7d195e8e0928e8c531d843a9871484430884a0242dd89062e62082c10505b9189e10e86710c1d188657b8a3b162914ce5608b850c2a2e0a073c53301cd0426084810512ee0ad230dcbfd15ce18545f44405880a4e4a305c67f03e917fe5fc8d2b17b117c629284b88bc3404c22691648b9b27f45f889f5091227ea2e0c2c3059a426a2cccaf115d21224579458d97de2fe42448bfa8b130dcc1b38bda8b0f4b944c445378a6e1322298c03f0a6115462a88a8e828b05145b64581872222a22b7d14b203a06048374557a046060483a452ba29640748b5906f22f614ac895453f8b7616cc3184537a7261e6a145c64f27120a2c1314531806e00ec7e440a1802a02841e092528a5f1d543a587148a57060401e4529aa4a31821a9cafd16060d4c59a45079f9a2a221e0c3c10051140e53a8aab06a629ea27fca051a5628aa273c5b50cb112c6258845e89cb276c48e89db09ce166202fc05f0a51134e298852708bd0f0e2e9918f078512f65cf89e909162e4a1afca4b16ba0d7c5a544ad859a50ca255c367114d0c0e24483028937005410540c5923e03120a5c74d029504ee322813a88030004a69403d807a1002156c7250559126635484fe88d70e4c235444f807e4eb210ec21d11a9086e280821a888b1ac4313406f80de139210ec0010ff9030610e80c08873182c02c443180020a3a210c57526f50fae0198780879f1dcc3a143c182e65642124c36704910d5e3b58356877b0784abc41d18c8207421cdc2410fb50e5e8e09404872b274c5904375a1e643c42238fea852f0dd4307426584ca0a5c5524351993e324c2458a1a861f02641a842ff802a12643ac4203825245cc80e844b22d504a6101812885c731441b88a7a85bb042402942ad855a0d0a158c6a906890a5e2aa8cd4851b1dc4410428b86760bea139c1f90a6d09962c093a101c1097e5318bd706d62faa073c0e7055104a6094916711e508ae1b28ad2842b213c02c410b8ade031608580c483f708545b941df846e24c411a40b181622e020dec6750c0d052e0ff87550dce029a075c06d241102d60b881bc802f149c2b1400180020a3405a8abf002e2b4c0f4836506d60d4c55c8a37157a049c9cf40b5816a4f34287800116f502d61468001016a2dc2062ca4d06e22dd205ac6950456005c146800101d6052c10a810b0ade051400081fb002e077c1ce88050fca0a3414580c526ce0c5405a414b802e000413981e9002e0d2c00088c90b1a049c0a58bab06a64e7c5b4414b869634ac2a0814a81d708ac00b800101d6042c0a2829709e20004464828d0116105c18a894e81d713c400b834b00022324132825f011603ac20b426583d21634093885302c1) (q (ReplayFast.packedGroup 6 0x21c41b8833f01521be219fca6f14f62a84552931d10f5089619f80f1044a0dc219fc2d524c600ac13887ef10e2546c1b8833f0d360ca441683750ace02a434f8588867f498c00882051866080c475833f155629ec54c8cef15490dc65b88a51173e51345d1433f83b202a41378517200905e6a219465242218e43b7825d050a05e419f8c32816f54e43628371016d256e4af836f1491255e8128f5104863f7a43cca4316662cd443c8b2c92ab02a41b983759f8e1214a4b8ffa816f0dd436280b68c73190c31c82e092a3049c2b6493781861b142d748e7957a2b4c55d81ab15a11fc65b89337173d1f264aa8bfc812f025c8a54439846e181c91884388f37174430c478d8f1a28ac2438cae8f1b120c2488a1e8e0b26f44fd89f1289a27fa0d7c22f035d18060ab8601033d06be0d786c197f22fb42a78bfe835f06bc5fc4613a1d6184c85546bf909a11444a8435396360d4c35f45fb850a17ec2134347a0c640ac8218f5f1f8e17541a346838f4a3602325ccb3145e123466b41af97fe2f4c0d78bd8879f1db41e744378f3610da2c9c37726790a0e32582828a8708043c6442f8ffa00044c9442183fe1b021d5c3ab0a850f8ea0888e6829f15340a743cf891a49321c9c38908410e3628784f1027e0e342f3845d07f60f1c22c94d308f2498c14c8157063e067c08a8449030a2ff451c8a6914ce26f41e787f0871b055c0af8299063e4b1c0268319052607ac1c685090a1e04fc64483650f560f8c0cf841307264684217895b07723e1a1f1c45b2382164c2099211106e10cc2e68f8715d50dc61b88a5087270e4c3fe856f0866045433e80d7020a0f8a30fc61f201d195e3418bf882872eac5d2854d14a904f69488705028630ca08ac115027a1f22217ca4b12ae06121f1c3e3085d187e88a8269215d164e936865687c70f8c49b45538aa62e7a20dc5930c3e106a051c1c10392028a09ec49502792586aa48f7086e30db41b88ba292bf0dc41b68ad292b72bd44e68af315e2224451c47ed96aa29941b98bfe8c771fe40ce4589a0163eb489c90eb0fda4572085c10b0b1218ea2b7d2c7089106160c2856e92af2d6c4ef849516b116262c4810a92ab2bd45768ae529264e9a4a9c101276a0cf41594947928e104a09bd3a5026d0cee19d80588d471a8c3e948c98cd23e1c55c441f8cfa035c20f466992a625543344283850631d242fc4cb1192217a2c9c5930835255613682671fe5254e7ed908d04d6429a493d189231a249c0ce47618e9a1d824a8c0392955111e83684471fa1192608282b28b5716ac32490cd20650b0e1619538929f076ca4c49019202428a4a6d00b01be3eb24a5d06121560b448af4097a27e450c888809721d50c46196923084e716f418882728b3f142437543918c860e3c07f859f07220c241704485890a403a2d5d05f0b5642a24a4d1bf08f619ec1fb493192622fa24a3d1a11f0d241e03283a8844f45248a686f5229d03568e0940501a906160c28226907707b428781608f7745cc862911722f638f483746e1907628aa2ecc6e12495079e0f389068a3b1eec193421f976a2b9c10f8bcc89b734e42de8d4289b3176428e90b90ba242da073c4db09b2039a4a2c38f111e1c4249fc1e50f5124f6184833500b124de068847e92430e3c159445f8ace117a217c02901a210ba356c6090d591ac663e861518fd0d1e06f90ba858b0acc3588346830b06140c38fca80e701cc01442bf858a0b2c15f9050923b079424d448f927a460c249848f142522f61188326839b47e40e688bd025524162198be080a31dc402846578cae104a43bc91d190114a68c08529091e31c23ddc6e706b11eb65f58bd717ce513453140d588f611e406a95448af3499ca6785bd0af1171e0e181bb032d12b635f8b1a8137026c9d44307860e0c2420fc2b90b8e014a166c41f05990b3e1679034859b0b347de823d21fd107e1668243047e3e32161c93712420b0c482907d048242721dfd0ad21521bd485742c1858240c2108c9cf1626125458840b79f7e54e437c8f870422254c04a841f016e06043d687b10f7620748ec83bf2169107e81e841f095a3d9c11f8f5681a3034443b493da30a318a2c2c4490b0a17021acc359064d24dea9c8921121924ce3b084ea8c0315b48fb8600926327cc24a8be68c03055c3ac441f8a3a107a2e0c5c12a29064e2ee8600831f064c0c7805286eb3e1c1ba8451088624f2256cf8d1f0a12b47b54141940a28c41b589c48147028c0a0408f811e105a495d1a104721602494d0a122360b1c89e433d8d624e6215cc053067a0ae22ecc51d0bb217548b74921857e0b347d18243225d247e0fc926691db090c7d5468397fe15145fb454b8d062cba006c00d0a9623b248ec54518f104e609c84eb0e9a2472222c1710a710f3e30a83ce84cb503c22240e184ca0382127cb2f049e2c0a48ec7550eba085248bd195056e04cc0b04445846e22bc22280c09227526c9c3490d9efa434c1209088920b3df41618f6e834b2f645328bff17ee075c0d294988cff241415ac2b50cfe0bca482c3470b3e070c33f88369203450411f90e2842350cc87a95530bb208422e0c5c12a2d1d863aa875d0ec20852265c6450995042608482b691d74e4c8d087d2892f125ca0f45ad998e240466a45658882217c2b28128889311242d690c9059e) (ReplayFast.packedGroup 6 0x127219dc33b15ce14647c342b5864a14ca0f8c469083502de0f4800102ae053414882b5107614142888c0501da0afc0f8831f06320e9c36580b718ea0a0c2dd85c30c9e1e4205bc1e9057e0e7c0f8831901da032411a831f1076000409f92c703d20afc0f994030002156c22d8365096e02dc586417384e2088c0b942b583d20ad41b8c31f057d0ad60008371064a26541c68371073e0a1c18c8291029a07a415a83c104a10ad61c68371074e0e7c143832506320a440ab81e900024bdc90c88af07820ad4963843307590f064698566875b15041ae86690b321eac362435d86ba2ff45258b5b167e2d6455c86150d150e361b883250d960dc414381e9071a03b4063938e871b4b1c1b883a7073e0a1c18c829102ae07a400080ed2432031c1bc838d086616321c6c9130cfe1f9c09f85e712f10de633481850892292a1b8c1e9057d0da613f889686bf1d84277435d96a62d642448b5a86ab182c9a342ada29a23b485340ff81fe0ab219dc35506763e1a1acc8e715710d56560836d147d0d4e5f38bd717ca2d3c2a38a6285832c441608c8e8687256c454433f830e292a0b9c173064d0cce97d82850fa647820bbc5d70f2d05ce1be833702e605dc199892d26610cee283836d0ded0b761cf828e859f0b34167890c858b1cfc56942ad855a0a7215fc2bf01d90b0630a8c8c857f032c14742b9858a245a155c5e728f10a065c883ad05ba2ea20a1ca530285093615f909b0582429a0d1c177034508964af8a36835f2b2c566854515a506ae05480bb817640320d2c6711309046669e8118834314c4494417987be1c720aec545195904f649085a282732d4c5a88b3f16ae11b45a540c586d222d446689ec811f023c050862b05320c9404740a1811e02842f283230d9e09343528365113610c419188d68143023c2898629076e14bc18e832506464a5c20b840f114e05640a4808501120a64147877f10860a8406287cd050a1b6c4638837237e1e9c0504137957e2b4c4668acc81372fbc41e89f6811f026c5e4808f0136054c0448085029205640af8137258e1ff464487ab027e0d9420781390e9e1d5c3b28641255604f467883df05320a0413d839f06320d548db843306861fe45fe85cd044e19a41af413d8eca103c3fe94ff08e211dc02987f902ea117a09cc08f0136057c3d5840f06ca32240a98089010a05240ac8137258e1ff4148829905260e7c1d38319243a46840ae802901de04e41ef8115027a15bc575413d89b204542b7901724f21c0209cd4ff0dd6107c8e080a111d5023e04d808f05320e7c1c641378136041618f829881371a3c04d82910d2e1faa078c2910429031603388a505220a3c08287cd050902ee7a482411fd1026e3fe80c5026e02ec078815902920214044810f05221a5c3478695051e32c4029867904fa026c329865505561f3409c837f064e0abc28e41398112021465881590ffa043c0a4829100a60a3c06b8bcf0cf223fc2de84d3096d026e078828f018a05643fe80890176021408781490522014c13e80d70cf21a5409b8cb126060d2c0bc94430136484448c832711fe138425983310ac61c5c4428129001a30fc6518d01152104161878c3281e30e7c05d40d996c62e845d18b5503562d9a05dc0c5026e05e409c80d9011205240ac9303051e0c9c34a840f00ce1a3c34b8291297601d43fe849b020a194c32a82ab0dce160409e8107083e0ae407880bb04f2114c33491910c2216b428b8771252904f6219851d072e4a3c2168657034904160ac8067093605241478327052252ec3fe8105060a06840ae8028820b126c2b6829129761ff40d78647061e30cc09e83c081b3031414483e3074a04dc90e8695081e019c3478697052205e409c94bb0ffa0524044831909360894155833b0b4604140838021043a0f8406c433b88662d541178452855719543299277109e24ca112c56d035e168c4898021001a159420d8b8a835f10cc360841b0a562d445ac849113bd068648c82af0ada0b8c070894b035d05e634a9296827304dc0628315114e0af4a5d87fd05f60c7c9818159010a0224148868f0d2a0a3c0ae8029055604343fe849b040605e422086530caa43dc09c91910b5e184406180a90a1905e6101856d06a60384309415d80420c3c213413782be0312085c87913a9031634a80c481e32d545d084bd14a22e7c4498ba2818b04dc20984170a12053434b80c5073e0e0c1bf8327051e0a9413e88ad0f99031609b8413252e105c278850902ba1a3c34b8291258e4c0c0bc81a1064e03140788309020e1b32078c327029a0d649d986e3043a1802062c10b018a54e4078410b8e0a042ca9c87c883434c0c09b92c70826105c94b850902ba0a440bc868f0d2e0c6414481a1044a0f641794225a58e10cc57589472a722d544fb8bff17f20d742458bd317de49f464c41a188264b1c11281a105e61ab408385a311a60cec41b80210036159406c83e108e6087405b8b1a844b10cc57584330fda54e20bcc4f1280a46841868305072e09f414483310866097429a86570bfd04de34a8315063e4c0c2098417252e4684284815d05220a3c34b868f02f2194c112833f026e0de41b88285038648443e685bd08390dd63428b7286e31d7c8cb825c826f248c09b433fa4c6530400885c7273e1a42112c4f123420f4c11294c101e2))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac288819b03c202fc14185630e560204289850b002e1ad429b9585021211d438180588507066c27585110ac602fc285816f03c20e3c28988c50cf61cac388419b83c20dda00bc16f071e12ec00b833f0972499439588ef25fa16f44628536802f12ec1c780170ac614941a491c10336231400385bb18ea25220cdc479050611ea05fc4eb0a1614440f080bf09760ddc0cd88d486ef05bc0cc419b817e066c0e4850b097613ac288816f071e078400b83490b721c420cdc50b09d60e3c0f094650f6902fe27585110102144c330819b06ee02fa0cdc4eb0a2205bc0f0819b086e1ad42b144eb89d605bc1c7825c89d7020427784eb01ae0c9414a44ef89d60c9406b843089d7055c0b781e109d6066c1bb84ef0e261dfc285851301021ff4381828f01a619d413e83f30caa183a277c08103c2055c0b784eb03360ddc14c44eb8a260c942a0851109e2140a20bc5e7082d1346268907e85ff041c17f44e7806e09a48f644e58b4a181215dc23b0b7a0aea26cc5e3121d134e3a68309027913363bb86fa897b283462d8c69090e02fa25bca0d18b6124463d44b388b24c02244c723103d11c658e91788817160c63d42598042004412c842687470a64149921d09c908de18a926c81d303a414941a18baa01d416e861f090a403c67d952b04a6179c0d040e98c8e258a02fc37d213e03a486f912d046e44bc2ea805f1f4600c402a8ffd01be094c291815b224a09a434091050743179c67d425388a2037c42e40e981d244bc11bce6f01d71a540e840e99ffa0df484f805f1f46090c2ea80eb04ee4414138840b04d208043e787d70fa21f7c3d7888904a6169c30c868101d107c6121805703e103ae14780eb1f4608a618c93da81d708dc897837d213e501489380eb1e3a08a43e880db08e103ae1478ffd06fa427c737826d04d212248919105066e0ce41d083a301d511c6444847081d30df484f8037027e110407491ec89130df484f8269264e4412238c237225e0df484f82430baa5014893864d052511ae34187d6884b020414942378c0608dc481831b051d102e04a8093081644a2046c0810119102e212910486fb4b1c17391231ffa0df413581cf22090df696382e722460bb482a8ffd0302017c1be801f14a10df67fe837d2466023c4f1437d80be3e8c074c0df2259017ea5d80e900be2dea074d09f02b205247fe8e6f04da09a4891910501d20b7202fc15902a602140a494bb213e020404783ff224e102c89780450ffa39bc7fe837d051e017c136826922464414074c75f0eb5017e14782712976427c82a803b0baa17dc737846b01d2437c11f805e81d30a3c13e80e888d73ff482a912305f610cc24d8ad486fb3ff482a909f063e0e7c8918433123a06041368a4a842b085423840d181a24b9a1b8c479237e0d761ff83fb260d0d5693984ea867f1ff4009801b11090cee00a892683174e24141805881bb06b406e818a865b0e940294329863207ac084430782162b1a063c453018d06760cc82e903390ae615c887718f5021e0e1816f010d0bfe1838108818f067c0638a5085931c9c1e442bf81020a62143c2870ef22cf2143cb370ee62ce2131d38f0d8907460e888b684a300e4266933484471dc439c420d88f211fc0e4885e840300dc10641f1806237fa09ac201026a07a613182610cf20a920f3c2c92625078e13b878123bd073e10992c724c6004461981cf0c8e4a440f1923329760bbc16a8001011e0ca40158b7b150a28344aa8c8083c7214c15241cfa58e068e0408104831b2e0c4f18495170105d6634848d141905ce009801b011904de5058a01140628642a48a0882072e344b0826d0f7103b609b8ac281d3043c02940cd8c3e1bd4ab240cb9f8e18747ea40c7818e2e9c2ab40c7a0be40240c19156811707c4045401f83c6007a045c0cd170249d45b640818522020203bc18d00ed020606381e90102052404580e900a6079c31640c9917a0a3a063c08103d203b406392f70192040c17f40b78d8a2c32040c291016e032c04040b7816e07a4aa841018186552a065c001011614fa05bc08100020a3c19287aa810f24241424081800202dc04580cb06460c5418f8149020211ac043808104e2088c0ba81a3083e2dec5428c7d08be31fc6088c3118f2308463490530ef61e841c486d70e4219949ea4101883a032e05b810102e6032c0a4846b04e2088c0d1831d064a0df40f486492426054c0458001120a1c1c37f88f082e702dc0a4810108d609c411181a3010e032c909808b00020a1c0b98a73161a2dec5f0845f0cb904060808325051d040605b921302a6022c0f4810103860a3c16e81e70632068c32486cb120904060e780b783d20dc49618101016e07a400082bf243203b418c921d050e0324983823504260cea081c39f057d040605b841703d2000415f921901da541497b831f06320c94143839f074e032498388af020209441aa8417009204ac0818015243a48cc244833f0d8a50dcadd832d0fee106a19fcacf0df20b0ca9c833f06b912262e088c884a331d4468825088ef2fcc4bf824304824f94486447187660fda15ccc310bde31ea080d307122e04042e18c75057111b651f8a8d0c2a2a2a22fc6b1161902de0af80b6883f139c475433b8676009220ec31f051d0f7e38987aa87832b9493a8af0875b1b5460a438d8bd6) (ReplayFast.packedGroup 6 0x37c004805520d200ccace82d5238a073c02f90490656024c13584e507d5018602194bb1ed241cc06f800900aa41a401985e91c3220743d892c7297a47140e788f32091002602185e900aa41a400484410896196c322906c8087002483980610362010a030d0371ed207fc83c80611fa101560ff8055037e3da202ac00900aa14ec8364055a0f248cc81b80831e3a1f5c3d780551fa210640599072810741e4919903700aa3f4403a800904d2412413b80e88017025401680df00164faa030c5d500aa0024041906b03e209a4136904919ee1202004c0911ed20004004869520f241cc1218241206e4104963923303c63f448e2808f2092037c13589e280133f4403090370d2a41e43409073001241042fc8625246641a2004c0911ed241cc06f869520f2018481b80010d02078c3ea89cb24664b1c824906908260af413585d3109a189422893792342419440985a900120bf45e582da80c31a5483c80911ed21a0402a907301be2564835860d00c10246048806720d606fc1154091836203e48358091045503e60d88001040203e41d4906881f31a04a5d9037034241e44ae80f920810806100844126c908aea5d903720d200fc0d090790baa000434085f70456515431b888d0fb23a540d889cf015a3f42115c681034241e4a5d903720d217dc1e985d5047e410403286f3040245fc40a88890c2e1bb40d8815f029241dc2768470840341a47e8845120e507fe6e080ea8087020409f94bb206e3f44021906d08b60a640f98cf704da0632041c60d010503e630694bb206e3f44041d07300c3020c03090788123011404640839b821a541ea922f04720242030c0f900e2018412187f304763da411b8305061606c45a783af073e0564041894081f309a40d9904880c3175410087d70f5e206c42690690166116403040b3a0da111c11580b301be3da2030c5e703fe246c322853b0d2e24aa021c4190456410420c8fd1297640dc0d09079047e06c456082692092191c9488043011a019c03080f920d5010ea5d90371fa2068483c823f03622b041349049083211040078011008a010c8348b0b12ba118c3408c8907ea41aa115d06d036252ec81b806501aa023440b801120d651d47e88463209209a45bc41bfaaba06c60df906920e60ffc2048081297640dc0d090791b8208ac1d18299047e0e940d89040845708b41448cf7045608a4820422b845622343ec88870f1e06fc83483ff20d641cc0d09079297640dc2ea823f298a41b426490491fa2099c100422d8456221c8d381bf20d20ffc83594bb206e068483c828f04e208b439d9040845b02140df9069051e102483b94bb206e1bcc13b82a1045908ae0d09079037e41a41ff840920ee41cc04094bb206e3704115823f20820194379815903620a84114828f04ee08b68248fd104d2096a0d8c293053206c49c9822c84b7019420483ff0de64e0498180c284530a24114422da43a0c7c2e6422b834241e40df906907fe41aca5d903720e6102404085d528aa1a041d141bf81020eec04741b1857a0a4c14c827d04fe0e7c1d382ff075d06860d08eef206d06860d080810bba1a54202829283434f8c83485db007e41cc9c1906b00f641b42218463078a204c3c791bd298a38548208895209101ee322867680ab41048398055036241a42ea80311fa2111c06f815b0d0214ea02ac03120e6410412085f90baa081402a8fd101be056ca94852300f61a04824826d0f3e191c83291a7045a09c4a3981a08363094c7e841af80aa090c2ea80310fba469c3d2881b110e01ec459849305e9066e0cd85550a9e2a220cdc5511921062e06f81b08313070c0dd8198801746f43c7805708c6002c1ed406ba5f61f4c03583328213195414b821c81db0cac5a540a185320a3c33a828481330d345f58bd713e62f9c4678bdc808f005c04087fd008e062200bc01702de03b40a482a5014202642978349068a09e416e4099814204240768149054a05bc1c786ff0e0e1d6404c88fd11c5026604c818a8143020400b83250ffa02842e185b50d5223e43bf82be814303b404081e102120c7419182b702e6004c05091b3067d04ce455813313d6120c4f34133890e12445cb40ed81da0c8c0cd40ed864a020414c8017076e14bc0d780ed0212119c09983250646078418e816f071e1dfc09e81bf069211dc147825b1136105c5f041af86464b1a076c01702124c1c192832303c20e3c04081af076e03b43a182fe81db005c0d7852f063a05bc07683490e8a0a0a0d7c0170212119c099832506460c740b7838f01021adc24c822b03120d0455f89cb15a6076c3b88399100a201c3f2889f035e0d243cc82450cea19cc55b88d9158906be56987170e561cdc2a0859d035d0d0600b81090646119c1418e1327b903b6192801702de0204297834506962b0414c808113960c9498182a1159a1b7436d821d06c603b2141c18906460c941b0801702124c1c0f08081051e19d414285a1051e096c3bf87fd033623e432a84ac83370e3c1e84189864a0afa084c11f024a0c940a387a3054902fe0b789530681005e0ab84eb0a161444289838f03c2020405f8017033604242b1872b0d6a238421a843b0e21042604080bf05064e4c0c484eb0a22066c0f080bf0ac60204289850b002e1ad40b7838f06ee0c740844377820e11d412e4109871e)) (q (ReplayFast.packedGroup 6 0x135435082a301f605941534175810232b40ba855b048d0506665855b048e31f2098c807113e203440195730102059c2a692f508324704325876b026231341b592c8826315340ea848d03ca311207bc1ef0102271451881b51452073c9ae8a05028203dc09841cf81022832098c081146204c44e241b5810228b42ad86f1048e05d2098c081039d03de2a68719100e227c111405b83de020402d89c5146228b40ef846102ea4d741238a05028215042ad81d7293228a202dd57303de000c22081f726ba091c95685410ab61da407b805b15522a9c53d8a5b15562a8c24681db0cce1c6454c821b15421b5443f8cf480b703dc95687692ae6000c0ea805b18a233645e38cdb199e12341ce8cb50436331c36a81670492199c05e81d5101a201440181b50fca21fc91687211066147c59a84c50c2a133202dc1d501ee4ab43a587692ae6000c02d8ccb18922f14666848d1dee02f43338cad10122014403821b0fea1f9444f8cbf245a1b54122835727ae2fdc6128315182e04bc180879d053653da02dc1d501ee016c0f28c4c81ef0e141c58bbc80b712340ea92ad0ed255cc001805b03ca2ef202dc71902ce075405e866700b60b8c1b58315188a302c10d8393188d016e0ea805b2932313a02dc667017a1c640b381d500b620144588ef7249e31145ec821b062a311c1c98c0a80b7199c05e87190fca21843ce887f245a22fc97a85210daa1b5c70a805b01ee20bc09841f783de02046408a8518fa05d437881e798f21d4c5bd41e586d652620efc081143e28c43788a290e32077c513821b1419077e0408a2d13de199c1c58a312ae628bc3b581ef138a000c36a887f100a28349ae81cf9dee28120d5c01f258d00ee168803a832f0ec407a936282ef135c2f8802107ad044e3df8112825b468414780a111d6543a025c1e5032d00f60c185f2803f007c02582e705aa0bbca5d81cf246602040478177035604b434a81fd03be00f41358a51193209ac0498b6506560df47d08f9d0ba21afa01ecf4b1e8e00f47aa41df9f263e6401e8f8e825b0bbc16a82e70096007c0e79233297605dc17685e924c6003c040808f05320c2c19081fd025a294423683411ea504b62e3812c82ef48cc17682ef05aa0b9c025801f29760204047820f064205dc185845f24fd05de17682ef05aa0b9c025801f2976073c919926300560204107808f057a1a540ef927f1eb207dc2fc817703023d2c7a38f451eaa0cac206927b03cd05de7b2817f1f623e947d58f491f361144328869d08b605da107c17f011e051410741779f623e947c889731f5205dc31f83aa841f3ec44b68fa483fb3ec47d2803d1f3506ae7cf8fb31f6e3eac7ca832b10de489c0f340ff82be05648e4401f85da0b9c07f801f0bd2073c931800f03c2171c096868f0d2e0c7c05086f3067e1b32096cc890cb20a4c14c883f0b7d007e07f807505ce0bb400f40ffa4660d24040810505ce073c0d592330bd2012c16a82ef03fa000407f8651069a3ffc096900e8357068c32986772466068c000808f03560c7c0a241ab841e068c0009233011e0b9c03a8a0d16f62a140d58b0c841f48cc0d18001011e0b5417381df028a012c177820e83bf0c4c14481de841f00040478a0d16f6083c542417782ee383a107c075015212147ff812d825a3fea025c32324c6012c1a482e729760bb41b0801f06c205fc17682e7041e52ec931804b039e0bbc00483451ebe3d9c79f8f611ec63d6c2e8834e868b0d840bf82ed05ce083c931804b039e0bbc0048363068a3f3c8339071208e175c1a7c451012609ac128434585da0b9c10792630096073c16a836102fe0d8c64c834f068a4144822826b1c510d3e7e28fc306562d9418f8924868b0bb4173820f24c6012c0e782d506c205fc1b18c990faa037c1208a1713c6280430a826b069e28541a2828914050d8e7e3904320ae418c82e80930ba6037c2cd436185da0b9c10794bb24c6012c0e782ef0012020418f836083173f1c831905d031640ea1b0c2990d0205147af8fc72086415c831905d01be024c2e9849f0b36285c5018a190dea513207fd44301fd0d3618f8a72862f1c2c82e420f869a0c5ca5d85e324661a5410743178d2a178c1738321062e48cc0e783612512023c200868886c31a5434684d90d110d3634a83de86930204047434585da40e4147831303bd0c2e31a8321239500c618588ae805f00c4818802f1eed0d061358f96867f16f467c400b80ae002a140c281000204ca01dc03b0bbe11ac9ff4333a8c61d9a194c31f06510cb61fd88da85eb1d7426941a58c46069216dc64725210a5e1c788b8850719041c84279857a161212dc0db09e5072e0e585868473005431d422d8102272a03fc5dd0d2a18c403f422b97ce2f7c28c848b0df908061ee826083ff00540f0863a83e301243d9405580aa2d3a0f1c62115cd06fe0ea83cf0eda2b0458588910ff62c443788b0e835f40148068fe91ffe3d247ea81af23c906c67f0909304d655920d0ca510aa62e8a07cc1e1110903a61a5819f0d8502ce148929104ee51d43a2828f013a0c2c19640959e9e3e541348f768123232c80e4031806200ec7b1408381061dd43bb8c368107323c3be8c3880c3018486385d3216501862ea85db22d901564f980a914c5010e3c2870e80133f44021806120f24b1ca5d8f6920e6) (ReplayFast.packedGroup 6 0x15d40f881d102561c6c0b480ef095d083601392a327c61edc1068177904620bc0d3407b8bfa083469d40278d92009c3e385d70ec60a7c03d8728804f05dc3648027080e10241fd87630f421edc35e85fd1052208c3ec882f034e4a943f18daf04ae1e0a0d3c44108b21a4c39440278aea15c43b186b9004e110422c87290d26572c41840278d72179c364813b0e52069c37686f50f421a5401341a78aea15c427a8855237a10aca3d81a682ef0aac3e381770ec61b242eb829e82ef05dc39442ab82ee179c3b187290556500c3ca42ab8ae615c42268693106221b424e95bd0fc505de364876300f612cc3e3407b80f61e8432282ab0f2a116c32f85e90f0600e436886bd02ee206422741778aea15c4425885b1a7e1c6c0bb94830d710aae2b985710fd2115415588190e6621b4331855902fe060ca7187e2855715cc2b887e908aa556a12ec7630f2a11543e3420d8aee15d4adf41ef8aee30f42b88c430aea310410d8c2c83a70fdc23981e6825330cc3344043808607bc09f404399da0bfc282851103de5194a2181d30b66010c106872d02520822106c30b07b1010e676868f03c207bc021820d05fe143c0f780810979074e0f782ff0d1e07840e98ced00860834040850f0979074e0f7946505fe144428294430f0a0914094c3190dd5010e17f850f0a0a07bc0f082ab04ba16c4304804305fe143c0f781e10a0a04a42ca855d25f6074c3518424855704a42ae81ef03c2070415581e105fe143c09485950a0a15740f781d30386173c09f41d385f60fc40e9816f246104a617f850f0a0a07bc0f08129065a2b5c1e583c9038605b40b8800f0b6610f44a4412986160bfc0f781e1029a297c094850f18b50c2e0ab82fe82530aac09442958cf20a52180c467010a02240ad42ff81022c743a442fb800e0fca179c15f24390bbe6aa805727e10bb69ca8cd285cf271454c848b15490a461ba89e080630a44018407f852201fa172c2910c5d0aee14882ba80870a4402142e18522122216ac29107b90856148821485530a44154420d85220832168c29105fd01de1488076856b0a441b442b185221922157c29112790aae148885e854f0a4421c40e78522039a151c291123d063e148818e839b0a440e6421985220862146c291114109de14888de84d70a443da412185220482134c2911245097614888c484a70a44472425185221c42125c291115d01b6148806c848b0a44387423f8522108211ec29107a1008e1488022800f0a44003422385220eca107c291061d018e148806284130a44198420585220bca100c29105c107f6148825c83f30a4412541f7852208220fac29103f107ce14881f483a70a440e941e7852246da083c291020d01f6148807c80bb0a4402e405985220162029c29100a5079614887c083bf0a4444c41d798d228342438c5a83a30b948d441cf8d3e4744a6c41b99f122c5c584854f162101e63aa8078836b14a4000866083173f8c7aa823d1fdd05d6022881082cb28bc66b849519a5005e1578017064d056e0f0849a829f0a440e84141803e0bea04ed393051d024e17d890480170504049844100163d7c9b2809d20ad05060058f5f0692011404984410f7902767e3845120b9024e04983490282002c7af80930102027420483ff08ba4174830819f074657142a5414180163d7c0498081013a3f1ca5d902b01d6418c11f903b069204c4204845d08b2416482e95ad20be41840cf905b01aa118c2c181b9153d024e0058f5f297640ac7e3803701d6418c2ea8b0d047e40ec032808d0022004c022947520ae410c1e282690126207412894330f620af427384db01b607541e68141056a0a620a0c29100ca1bcc1988229170e1c5c1468b6c813b002c7af8c5b10820d22005cfc7001606ac815400b828203ac8318243040a01d482e800b029e0d1a005c09d001203ac0a0802d0016110418b82ab09921a0413b818a80170274004905d01be03ac83181410bce090c0ad905b0016416467d80eb005a1a040d9818a82b7020422c89d0813b417406f80eb20c605042f382430baa08140168075029e0d1c04e905924b6002c340853b20b5053e09d8316813b03ac831809d2076056c3408cfa813b191c00a94750c1a230404e829d111e0ac20a0c0eb20c6090c2ea820500ea415c82e80df04a611449bc903b068e015c0d9905881d70a44075413181020ffc04740dd8522080202dc08103da55cc02d93290a82156c09781310282314466d8a31199e1ddc06e414183da016c994855b260631e4098812f03da016c9948541260607bc04086c3028230c40ea949882831c646808a048263016c98181ef150904be02d930303de2a1402d81ed2652156c9819573010232045068c7f18f22dec0ea876b06e602a40a780f7863e569202dc1ef00b64d7454281f30ab603dc64081e718f9016e07b81ef00b62a9c53d848d03b62a1454c82470de215045518aab0e3229ec361932280b703dc02d8c5119b21dec2468c81196a091c3788541199e03760b382491745016e02d80dd1dee313206ec0f700b63bdc06e875316e1037602d80f7028212340ba86f11dee312202dc0f703aa016cab9800310122034402880710a21fd43e2889f02620504246817527261bc41e98c7918923334123958b070a0dac2a08cbf01ba1b541ab8bf7062a305c09783010f3a))) (q (q (ReplayFast.packedGroup 6 0x3720d4c1a70d1e020404781a50d2e0a8c32983fb05fe0ff4098947f0092179c0d4868f011e0fec024813b04420a3c080811f084d06a63fe8289098e0e7c1d281a907c20fa411c831f039906a614e81f311f224dc0e28453158d069e040808f07f6179c09d8cfb06ca322432c9267044219b414941a581024a940474039a15a422c85190a500723dc2055c0ab015a29420c3ca191426280ca2689c082f30acc19e82b6806b0af401a410b874e1e2a084c3fb2601040604781870d1e1a5c3fe808f0d2a19541e38217021211743298681086209c40bc81a90d86069496194e307020b4c1758259035a17ec14582db066e226c1728f7b021604020d2c613034e43ac8a98175081244fc413915682f31a5432a808f078e085c22c845d0ca61a043fe92e904e60e04101829d034e06940bc820f1865042622c845d0ca619540e7854b25d20e0410186970d1e54e41398175053a042437287552781069e8a590ab21d645748058fad129a00de01b896482f3080c34b86950d1e023c919845d0ffa02840d38179039e106c3098ac682f3070c22c845d0caa09cc29e81790eaa0d7408441ad930a1d8443e41a9851a07d44c341a7811e061e22e824682f315e429c40e398be11e205dc389070a0e1c6034075849605c415340578c8a196201fc5090d6500e66a484630c66208a015c3830ca20514806802b00ea19441c18145242600e45608aff139e2c5c5848a3f0ee24bfc2aa80e280733f540b985e100ca241c0a984db1ffe002c2088ffa80570e0c0a28651201a40243408f4900ae00fc80085f70072090c7ea92331b7e46ac7ff900f00561bd41e140398bee19441c1814515fe2c5c5848ae7147e00e43cd866a80af0e0c0a2828f04e219447a4900d01763fa457f8b1716122b9c51f839b0ba219aa01fc383028a19448d0920f05fa3fec01f82431faa084c6df91ab0016403c01591a2807f19440a28ac115fe273c58b8b0915ce28fc3b881db0cd60b1c137403980ae221c445878f0f4a1294a00900709822004005886303e2403c2678ffe806700e4019803f1e8101c63068071047d05de32380dc81532dec0548a0c82d3291c52089b9148a07745bf40df96262c5c4e78a3f107206fa01dc5d1048600ea06dc1dd0c2a0c0c5ea80750d02036c06f90c705320e7c13682ac826b2f941a9816714c504760ed8bb280f300043fe837f00f2386a08dc13d055e07da089d29101f9000e001887e81f7078416a813480db01b411d40f38bda000437b40e583b21c7c4328c3b1406230c0728873035a1f0a077cc9114262a2461b8b810ee212ac071c1ad0491034663d811b190101fe28583f280fb3e1c0dc407b91060ae201ac2d10865009e0f593c48007009c03d87e301c615d4001871b0ae6009c03d87e3144605a407d84a9108e215c2b886ed00fe13e435c400380f6000c03e8015004e17943f186a727de034470e8527006a1e82071c2f10d9501fe386802680fb009c3f185750ae201f441088812ae63302001c07b0fc6000c1dd80270ae615d412e807f0cc60bdca56807d0f061c6c8bf8813108a129c34c8bb080ff1e5400183bb04ba01ec3f18763004e15cc2b881870ab221b440c917f03a101f635382f7176101ee013807d0e361a9c00187630aea15c407187a100f601fca1d87290dda1c24225869309fa1ae203dc0e30f42009c2f2807d0e361d8c00183bb04ba1e540c1807b1c39038e03e871b00060eec3b185730ae2174c068825d0f2a060c20191fe81a3000c2e980270ec601fc14f872880ff116c3228e0100420fb203ec7630006009cadc8849109620bc435881900fa01fc22587290c8a1d1a03fc027101e01fc3d0407d8ae615c422086930e52116cade879480f7009c2b985750ae21bb438486b90ab213e442b8868806b19bc03e400381de1d8c01387c70fc600d40018795030601ec34387630f2a060c03d80270aee15cc2ba80d101c62a7454d85010239038e3b187950306009c2b9857504362a4c5568729023a108c826853a81a3060c01385eb0aee15d42b88a97153e23d4557844d0e5219143b0937480f7009c2f585770ae615d42b8807b078e034454f88f515622abc21685f50f2503462bb85751532086c550407b8aee15cc2b88a8315121bc4543400388ba009c2f587e300061ae474b871b27ee0c8c70e4035804e1f8c01a807b235a000c00980450d723a5c38d847d28a101ee01385eb0aee15cc2ba857101c6115c2af8561078e26d465e8cdd16ee034425a8178806b01ec15e817f0ec61f8c01a80270f2a067c1a582df06f605a407981770352069c0898834835306a439e81ef2332201c44f80270d6e1d0439e8571027e1cd49b48ca882ef113409d872880f705fc3b187e3006a009c2bb81770d724fb43db820d0f2a0aac12b868708461e0c20386bd0f4201ec1218829104a0bbc3ec886d1e3a02b42cb42ab88820aaa106c0270006038c22b855f07f64fdc2b085770ae615d42b88cbd10b23372001c02727da1edc2f5800304ae509421187830f421af42fe88290fb21cc43e5870d094609320bbc7e3004e3a5c571871a81df1d8c01381770f8e4a8c1c6844107f61ae4a1b8795041a03bc0bf82ab8b2e219c8de81a6841b0bc401340ef8aea15c407784f7108d074617c878282ef1af401387c7254608343d081770bf903be02480270ae6) (ReplayFast.packedGroup 6 0x193c2c8411f99aa52646644097aa72152c04b40fd80220084095818514c902f605e8289156d03ee3778aeb0012457c16590d081db15fc11582070bd900de807848521de3ec4857803722c102fe0e180810532028434b868f0de60cfc05a40b383c2214c1808428811f46cc047407581fa0ac202fc07500be065400f4075828e047c092864701f5017e0c180b3064a049c18c80bf074e047c0bc8153296204440f0823d01d602e41ac805f02b60a2403a82c30b8a03b42e5415b828e047c092815b084902ce0598081011e50dc00f40b3824e52c40f0818302a60c640c784250d2a02cc0e1824b016d02ce0a380b2831f0c9409394b1051218d422f803c8307051c08f8125051e056e33c80b3831e007a018c1c10061019e32380b280030004033415589e211c2073c0e703c904ce3238282825f10b406a410d825e117c8be901f218e41c488c90fd22e9042e47593930c12011a03fc07f076904261b2813f191212c206dc6cb067e1b1a02fc05f270a002200bc017011d011634a81ab1f0d005e09f86970bce036c00b94052342246c15a4017a602036c08482ff027e00040aa9233002e011434786950bce04eca3d92a502160dc4099410b8d8a0dc41ca40db827e4c04981813b008a04fc0008b270151005e022813f00024c042f393e1002e0424593930306a1005e9808017027e1a0421781510002179c48d82090d2e1a3c34a80db02ea0b2206dc2dd073e246c20a822301b60c9c37186e7113a150c2df40dba8f60ba41cf810a802f04fc2f3891b04121b6c36e86df01b604fc2f3891b04121b6c36e85430d2a0e7c08681a906fe005c1c141518bce246c104881f001e1bca08cc185033e19a45284045a46604fc98086970d1e1a542f3947b0cbe5194a2186430402011431e825102a20464186859e82a30d2c1cf81511f0e0c3401f415189e24c0c49a4045a60204fc34b85e70cbe0804321813b0d1e1a54022813f2466179c32f82ff0c864a94a3d813b02a2056c97e8a91030a05961cf894282b71a5c2f3868f055105462f3865f10562e2c28d80908237067c1bc40458bce207c02282ff082a384427082e0823319a47c38ac2821b0bd40d4410ba60e0282019d437009100b60198bbb1ee600b47eb410585c60e0c00a40f782be179c19193e3103e00042f387fd0efe194c07ac23d11f1037e6488d2b1875033615e811b165502a63c683508147123c593866080cf19d4339945c80835014303847e807b55940d8826704da3fe2005d4bb21ca0054a5d815f01ea554c874850d08a2316c05180cd00ce02340088041001600f45428081015100f62a094bb10a6171c2af8c7b19022dec63c82a50b1652646198c310b6e187c19280f68017002c2868613033e00f2051c015019a03d406f845b0145033690e80ff0d2e0afa051c01501ea041405183a729760004593868f0ca60a248ee8325063e17b41308c7304a60332082c01501ea0afc0408b27110503d6098840e81bf2c34a5d815f21ca43a4205861281b70c8c18a86ea81b30c1406f4015802a0c94aae82bf010a01140a9815b064a0c8c18e840901020364379926d1c260a8206cc5e70202207a00ad55d08120bfcaae808501b60364aae8045002a054c0ac8141235a082c07a8105287e08da082c081063e040207ac1a301b1036e06c8315057a48ccaae840927c6011400a82d705b2002c04280db020a45448ac90a922b603d42e893ff01be43a2082c0d92aba011418a808501b60ffc5a0923327c600542d780df21ca4f8caae83ff2466011404080d9062a021406d8b410b5e005416c919101be2404aaa81052726096c1768cc10dea130c8aa4105883a036206fc08502b208d413e82e500ba0aea06dc015092e0434107802881b30364365955d02a648cc1ff840901024f8c06d8227020a037c1dc4105877e10cc2d581190b5e081c06140df8016557404283ff0102011409d956102b62c9c173809b0196060c4a540db97fa10cc2d5844902324644669816505da12442c18b271942115c4a540d9aaba102417f40a381021ffc21240778e1a50ea02ec085011213a2023c20125220b54619827b125e014a00fc081008e0c7c14c8049008e242c093801f063e0bc417481572b5a054c340869501a205140514047808e01740ab95ad009201da051d13922ae3eb48af915d1222133a03bd4e3258e1a540a980d1161a0364488404782a2049408f8047073e1e8c03b404782ae017434a8049037e1a5c04080a3064a0c7438a8047051e1b6c36e841f043a12f2051c1572b5a569405180d997c22dec1b78c808147453c8af840b22b501760ab95ad02a2054c040804904260d94644875100ba54bc05193d305320c6419291950b822fa45a789f317ce2ff457380db17bd028e2128c892a5e04fcad6808127264bb414c8319083e468492a84fb01bd01760a8808129c60e7c092811f052a01da024c04901d6054c0ab84148093020404781a50092179c09d87fd07f606fc02e85f507ce0f9406c88430dbe33ec1b280a306a9036617f80d90d2e042a06cc08f05fe51fc02485e70ffa069c2e1865304021ba48ca81050c8e190c0d4828303fe073c20d80d883530e7c70d41a78cb20a7434781f50bb10176040808f034a01240d38653035206cc948814702a206b416a805d051207a408041bf85e208f20d6c14702a2)) (q (ReplayFast.packedGroup 6 0x20491f805b03ad00c634a8b1d0f0a001c00080810a2200c4011816325de15045428c7f16f630c45068777049100de111812500d500c6282851103da1e140d5800700220004a329301287600c40e1826b25de15ac0bd8381040609e4156811680634c0404080070f0a06ac00081fd25de15ac14782db04fa0514328816504e206ba016c0230102001c34a81ab000200a43f0856d0ca203844ab40258156009405780c4804b26fc4e388cd1391008e34a81ab000e00040408b0d028a008c1478029004a13c40fe82db04fa035ca9c857d02ca11a46368187129e037a012c0810002001c34a8b0d004600a434b86550ca61ff4012832301e900a60a280d101de3ee407285ef14f10096008868f0d2e1a5458680230002001c32a8653035602043fe802901e200948bc81c4805300449838001000e05140d5808100520284392953880531c5c00080830d1e1a5c1478007028a1954008808100ce00a40b2894108d223ac2be8c730246201c44f8739190100a61478145035602043fe82ad00520c9c1298e45046610cc36c8055026900a6033828f01020c544758882804b019c3478697051e195432981ab03be030444d88f7019209a410e402380021e1495581fd051e09f402d8044802b470414740078d2a00040f08043000e00540119443004a06ac147807d04fa12840364025813a06d2011c081002a001c02181710996028c008924709e205bc0e180010b9e245405881371016249425f933703b64e746454015800e06ac0218011000202043fe80230386491c0b6816b02de05c42788025009a1fe4039802906fe2dac00a802b0e1a0322015c4330d2e1a3c0838d38805302040f081c30382195432980430ffa0c5419181bd0a2a0d7c34b80e6804b05bc32989090002078401280bf001e4b32011c081000200440f0800700860a3c9c9802300a6339c2af807a80471a3c34b8001051e19540d581e100220b6c2e3827d004616f408381f50bf601e4026845d0339008e0038001051e09f40118011260e034c9c986950d1e010c10e807f0a29008e34a868f0d2e195432980810ffa1d8410c8626800f06ac0f08011000202043fe80230ca6195414786970d1e00b400382150056072498382db09c6171c067806b09ae00a4026845d033a0092014c0290bf623fc19a837e805707840f3802b05f500b60e1816d010e205c038813b009900ae2e7805308b6339a011c001051e1a5c34781e128ca510c015896907e2008c09384dd016900ae0f091c10c8a462c013c00703a5009622e858f03310056a80893880271be4aa7802d1e923f548068fff1fd2176c1b34011803e15040ab8b1d0d2a017c08880010102084c00882d705d225442b3882d14e60144a9c82ad025e220a008c2130d2a017c000825f00220e0c0124011803e055c58e86950102017c000802b0882116c40b80d500be0e0c12f821301022c34156806701da00e2000c319063e0a24000805f00261a54000815302ae012c58e83190f0e1a3c199805f01020c7c00891ab00120a241cf8325002a007c0138653035a02da013c6510ad21be446981e2802b2d3c1618ac0802747e411a40018b6e00540f5839f063e1e1c18c801123560c940048013169e10cc000929914a20a24132802702be13c434a807516660b145664015804e0534004815f00260c7c00891ab073e0c6419281eb00621e1c8d5843300024a6414482650d2a04cc06e86c501a2005407d4031851207ac0bb86950cd208ac57386c5046a01a4020402780122dec009831f002246ac0048289073e1e1c19281eb0d1e1a540138161260e4f140188035038e0714573402780120e7c18f8319064a02041148173006d004e1798013063e0044004839f06320c945f0869503d60a243c391ab08660994013826300421a3c09e4027a35607ac1448787086609940138043010226e409588750909009e040836d00ea23a4065401380860c7c00891ab00120a241cf8787063207ac5288013169e10cc14d800104ca234c34a8075045a2aec05e8acb03aa059c1978ac90a0a009a03ad5390df20b3c166818109a209047ab40138f0e03fa008c00905120e7c18f8319064a003c00982350022054c01b8b7a80970c9418f804a806f0a243c3803700971e1c3478252806f52ec34783e3027a1aec219821e802306ac1448319001e08d40088009073e0a2434a938f016e2dea00ac6cb0ace10cc4698000801300dc0d28349006e095c9818289073e0c7c18c81eb01020024059804b033e214c2e3929907f605c40b6854100ea48fc0548129049a04e2004c695006e095c00a930305120e7c18f8319064a1a040a3800f002208d49c7856d01c2106c0044037802a4c0c144839f0f0e0c7c18c832503d61a0404087fd08820d24963813b00661a3c3298695047a11741e38371033e00dc98388bb006a026c07e403786e202040a683fb01ba046c01b82650866026a01bc19f0012025c362812a8013294436580b9001200dc0c0818b025500561cf81530292057c180815f011205240a994bb26060a241cf8787063e0c9404087fd0d96051c1a4813b0bce00543478653011e04c41f183710396031c08d80c3232208bc1b6825b06de2ad20a3c7bd0691038e0c980e2825722a41a18224800300041024051962e2be451f805115fd000615980010561049e02f8466824b) (q (ReplayFast.packedGroup 6 0x3f6c80f803b1f95003e0018001000a002c00683490066117422c828f04e206ac040810125860e0403382eb25d200dc0e78090801b0d24019845d035602040cf81850202294403386688017002434780050692179c34b800b001a017c451800f048a0b843aa813b1c21003e02f819e801b002c002800303560d242f3803328f619a4528856d0309002e0028081002e002400183490bce0004075834b27c20054005947b128600942b4800d2039002e1a485e7123608240f0805f0692179c48d9465288651ec00e803f06120c540d44009800a0d242f3869701d6057c09882c902a60214044868f00020a3c1a485e701021ff422e80f90202041413e80d906460b94090810f0281001634b80030d1e001432a8653000e05640a48153010205cc0af80010ffa00a40048761126607d405a8190801302040028001000600a432a8653000e057c0d580eb0ffa002c00780f50011003e000828f000e05640a48153010205cc8ee81ab0ffa019426d827d011a010c01182a5047a024c2af817c801702040028001000600a4347828f0caa194c003815f035603ac1918009046e052c13e85bd016a008a004c155001d00160038153010200040d580eb00064d9400482bd062a1a5c0058755014e0012007d0c3127500160308029037205fc80b80050e01002e34b8001051e0c54040800702b2052402388eb097900260008003000e05640a48153010205cc8ee80090eaa0bd400181ab010200a4005824d25320262005c1a906fe191c08940098d1e1a5c003815902a600043fe946500521b3405a837f0d56018a001c0eb0102002c001829300120a3a001c0810006002c1a4800f07f64e4c054400f8006007c013800b082a003c34b86750692179c9f0891b238201640378126801f002c0408003002e009c00f83490bce48cc9f0815123820a041ca86f9015e02b44e14003803e1a5c0138675001e002c1a492330102110422c845d23820124001819f0202019c00c860d07f608840fa821c8033105427880190342152c0e7803d02064ba4121835b0071006620d82911a562b340fd89108007007c005834908ba11648e08697004e003c040834b000604041c092e9039e00641cb841509e200aa00cc653069219d42f380810ffa1d8414b95068007002c1a4845d0092009c451808100160d242f3800f003e009c34b845908ba194c024834b005a000c52f86ae8007007c040800b069211648e0800f004e1ff433a8697078e117432980490bce0d2c0168019082a13c428b8385088a008446e810f046200ac28982ed00061b5c1d640218cea021c46e4019a3820e5c043819903760a149c48339003200841fc8277062100b68e086750ffa226c02c858101e24bf43698327002207842e484f1017600ac001c6e10a2e0bb408e8777024620244028851000615ec65a40038e5e000c016848b02b900b66578c1908ca3302015c51709fe49d40ed811e804f002c01395610691009e0058131001e02140a9808902b2057c00f80810692179c3fe872701ee2214082810101b6036413e8141021e0b9200fc2bf001f02040058349051214ec8e08114801700d4018802d0102002c44180070292056404080010ffa19cc9c8800f004d002e040802d000e47740af80350062116c00f80010ca601040d58315063a1b2c5f080e9001610fc0768c7314be25041df400b88b6007c18e8081000e0c5400086cb01d21ff40ac817323ba06ac339842d2722003c0218941060e00ac005404380c64be43d440278d2e19cc32a86530862042c9c988eb004e049410a4031805a000400a80811105008e1728022805b02049e992db010208440c693d3008200d40d584590c8a10b422d802d02be015c2d885b5057e0a4c1d3839f074a035c9c984df00a6010c23480310835010e33e8593010e02d4186841e808300d404085dd0d2a4f4c60280e308b200b201ac081096d00c60338f7a805b06ac1a487fd04224f4c0c682930532470406b939325da0e941cf845b0c8a064c1b28109006200b4234841b03663dea018c153063e0ca42198930805b164c9d1841f083600f4229831b0b060b02009c50f05fd004602f83bc800f004c01681c3000e00442e78031006a159a008c013005a070c0d5800700020204008852d006a467c34a8c5b0ca200a43ed819b12ad0046009802d013e04ec3228011248e070c0d58007000202043fe843f0ce6013423f804107061d7c087831507de04b2020c13b009a132c22d809f0c8a10fc2788041040630cc0454041838619cc23f865509d209541f789450a2900c60088013005a491c0e185cf006a00c434b868f03e601da01ac695002600b40bd80010022491c278808111f60004003820307020044009802d248e06aca9c95ab006900c634a8011002600b492384f10356001c000803106460e0c17181cf129624441e04031802600b40e185cf0022491c2788163000e0004040802901e611a4041857d0062061a01bc1430f7500d6347869709e2070c0db81ab000200dc191870d070600d43d64037800202040e1868f08fe00a42be80f309e2058c041818701a200c669582491511004e0d5800700021a04040878500624bbc9559403051e1a5401b802303fa15ac16d827d02ca194400940378f0a4aac28292ef0386010497d806b006e191c48483f102f6173c22d86a28083) (ReplayFast.packedGroup 4 0x14000808125c2001c0008005027e55cc1b28c89029e07b40d580030102116c14c8789243a28d418c814d02ae1bac1498271008e0432003c001000a55cc5e440058002000c3c280ff000d000e00980018102000c00081ab000a00241a48299073e019c09f803308ba0462004c00500020204149827f04fa0a641cf83a5074e019c0d580030cd20c9418f8995169e0b442e04005800200240af800b000a04fa005c001010200240058299073e06ac0758003063e0c940a98b7b0892186c863914d04da407a005c08100020a6418f875080130024000813e8013002400584f1000600040d580eb1f0e02041a483c707f6117414c8293074a0e7c9c9833b02d2055c0c2400b800a0026075800303563e1c586400581d6000c1a4923308ba00140ba8f8700022cc41e9853b0102000c14991c105320e7c9198325050e0e84334822d08de2b12002c08100020d240018299073e48cc07587fd082a02140a9893f030a29443348647041e4a44619805d05c9000600283490bce00040018697035603ac04087fd051e1a3c004800b0ca60f1c22e8033005e00341a5800f02fe078445180f90022297c0cc818903ca013c00d84f10a26021c0b7875f024208c40fc80cd2206093c3f8809501221b8400a80a5002e090c13a4017a182065c8184015a042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33366 : (runProg 6 (evenMask 217) (s33366,get4 s33366 0) p33366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h36 h42 h70 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z6983 u70 70),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4839 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1852,Z5573,Z1852,Z1852⟩,⟨(R u113 Z2623 113),Z6236,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3767,Z7180,(R u76 Z172 76)⟩,⟨(R u88 Z1165 88),(R Z5148 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R (R (R (R Z5773 u36 36) u42 42) u106 106) u126 126),Z2029,Z2029⟩,⟨Z2859,(R Z6507 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),(R Z4202 u84 84),Z7412,(R u65 Z440 65)⟩,⟨(R Z1364 u28 28),(R Z5259 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,Z5943,Z2273,Z2273⟩,⟨(R u92 Z3106 92),(R Z6634 u104 104),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z688,(R Z4568 u36 36),Z688,Z688⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5378 u36 36) u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2454,(R Z6090 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z6766,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7021 u70 70) u104 104),(R u65 Z28 65)⟩,⟨Z923,Z4877,Z923,Z923⟩,⟨Z1891,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1891,Z1891⟩,⟨Z2678,Z6274,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7238,(R u65 Z239 65)⟩,⟨Z1247,(R (R Z5172 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2083,(R (R Z5800 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4263 u86 86),Z7585,(R u76 Z488 76)⟩,⟨(R u92 Z1433 92),(R Z5281 u84 84),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2318,Z5995,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6671,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4649 u42 42) u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u88 Z1646 88),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2505 u104 104),Z6135,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,Z6815,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,Z7067,(R u65 Z63 65)⟩,⟨Z980,(R Z5065 u84 84),Z980,Z980⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6320,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3882,(R Z7272 u104 104),(R u15 Z315 15)⟩,⟨Z1294,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1294,Z1294⟩,⟨Z2189,(R (R Z5839 u42 42) u106 106),Z2189,Z2189⟩,⟨(R Z2989 u42 42),Z6568,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4396 u42 42) u106 106),Z7702,(R u79 Z556 79)⟩,⟨Z1494,(R Z5314 u86 86),Z1494,Z1494⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z6714 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1735 u36 36),(R Z5464 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2533 113),Z6166,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3425,(R Z6885 u70 70),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7124,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z5104,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R Z5757 u36 36),Z1977,Z1977⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6424 u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z368,(R Z4126 u86 86),Z7343,Z368⟩,⟨Z1322,(R Z5222 u84 84),Z1322,Z1322⟩,⟨Z2229,(R Z5856 u126 126),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6602 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4494,Z7731,(R u76 Z613 76)⟩,⟨Z1511,(R (R Z5342 u36 36) u86 86),Z1511,Z1511⟩,⟨Z2389,(R Z6060 u70 70),Z2389,Z2389⟩,⟨(R u127 Z3259 127),Z6738,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4788 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1797,(R (R (R Z5544 u36 36) u42 42) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2570 113),Z6204,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R Z6914 u70 70),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z6987 u70 70),(R u1 Z9 1)⟩,⟨Z876,(R Z4859 u36 36),Z876,Z876⟩,⟨Z1859,(R (R Z5591 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2634 113),Z6252,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3794,Z7187,(R u76 Z182 76)⟩,⟨(R u88 Z1217 88),(R Z5153 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2038,(R (R Z5778 u36 36) u126 126),Z2038,Z2038⟩,⟨(R (R Z2883 u24 24) u54 54),Z6514,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4216 u36 36) u84 84),Z7435,(R u65 Z449 65)⟩,⟨(R u92 Z1371 92),(R (R Z5268 u36 36) u84 84),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u76 Z2277 76),Z5959,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3111,(R Z6640 u104 104),Z3111,Z3111⟩⟩,⟨⟨Z694,(R Z4580 u36 36),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5382 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2471,(R Z6099 u70 70),Z2471,Z2471⟩,⟨(R u127 Z3300 127),Z6774,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7040,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4884 u42 42) u106 106),Z935,Z935⟩,⟨Z1896,(R (R (R Z5692 u42 42) u106 106) u126 126),Z1896,Z1896⟩,⟨Z2687,Z6282,Z2687,Z2687⟩⟩,⟨⟨Z261,Z3861,Z7243,Z261⟩,⟨Z1261,(R (R Z5176 u42 42) u106 106),Z1261,Z1261⟩,⟨(R Z2105 u42 42),(R Z5813 u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2947 113),Z6546,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z502,(R (R Z4276 u36 36) u86 86),Z7611,Z502⟩,⟨Z1447,(R Z5289 u84 84),Z1447,Z1447⟩,⟨Z2328,(R Z6003 u104 104),Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6676,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4658 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R Z5412 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7081,(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5072 u84 84) u126 126),Z1031,Z1031⟩,⟨Z1929,(R (R Z5733 u42 42) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6330,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3946 u42 42) u106 106),(R Z7277 u104 104),(R u79 Z331 79)⟩,⟨Z1298,(R (R Z5202 u84 84) u86 86),Z1298,Z1298⟩,⟨Z2198,(R (R Z5843 u42 42) u106 106),Z2198,Z2198⟩,⟨(R Z3013 u126 126),(R Z6576 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4426,(R Z7713 u104 104),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1499,(R Z5327 u86 86),Z1499,Z1499⟩,⟨Z2356,(R Z6034 u70 70),Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R Z6720 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4767 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1759 u106 106),Z5509,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z6891 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,Z7136,(R u65 Z126 65)⟩,⟨Z1082,Z5112,Z1082,Z1082⟩,⟨Z1989,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1989,Z1989⟩,⟨(R u63 Z2820 63),Z6436,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4146,Z7348,(R u88 Z385 88)⟩,⟨(R u92 Z1326 92),(R Z5227 u84 84),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2237,Z5882,Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4522,Z7745,(R u15 Z634 15)⟩,⟨Z1515,(R Z5359 u86 86),Z1515,Z1515⟩,⟨(R Z2398 u126 126),(R Z6067 u70 70),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3264,Z6747,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1801,(R Z5548 u36 36),Z1801,Z1801⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6212,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3539,(R Z6921 u70 70),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z6993 u70 70),(R u65 Z20 65)⟩,⟨Z889,(R Z4863 u36 36),Z889,Z889⟩,⟨(R Z1866 u104 104),(R (R (R Z5610 u36 36) u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2647,Z6258,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3826,Z7198,(R u1 Z199 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5158 u42 42) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2045,(R (R Z5785 u36 36) u126 126),Z2045,Z2045⟩,⟨(R u88 Z2892 88),Z6522,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z459,(R Z4238 u84 84),Z7440,Z459⟩,⟨Z1393,(R (R Z5273 u36 36) u84 84),Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z5966,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u92 Z3116 92),(R Z6652 u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z707,Z4606,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5387 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,Z6108,Z2478,Z2478⟩,⟨Z3319,Z6782,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R Z7046 u104 104),(R u1 Z38 1)⟩,⟨Z960,(R (R (R Z4888 u42 42) u106 106) u126 126),Z960,Z960⟩,⟨Z1906,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1906,Z1906⟩,⟨(R Z2696 u84 84),Z6292,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z269,Z3873,Z7249,Z269⟩,⟨Z1280,Z5183,Z1280,Z1280⟩,⟨Z2121,(R (R Z5820 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6552,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4298 u86 86),Z7688,(R Z536 u12 12)⟩,⟨Z1478,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1478,Z1478⟩,⟨Z2338,Z6011,Z2338,Z2338⟩,⟨Z3184,Z6688,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4672 u42 42) u106 106) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z6838,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7100 u104 104),(R u1 Z89 1)⟩,⟨Z1039,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1039,Z1039⟩,⟨Z1937,(R (R (R Z5737 u42 42) u106 106) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z6340,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4009 u36 36),Z7289,(R u79 Z341 79)⟩,⟨Z1308,(R (R Z5206 u84 84) u86 86),Z1308,Z1308⟩,⟨Z2212,(R (R Z5847 u42 42) u106 106),Z2212,Z2212⟩,⟨(R (R Z3017 u106 106) u126 126),Z6583,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4450,Z7718,(R u92 (R u76 Z603 76) 92)⟩,⟨Z1503,(R Z5331 u86 86),Z1503,Z1503⟩,⟨Z2363,(R Z6039 u70 70),Z2363,Z2363⟩,⟨(R u127 Z3251 127),(R Z6727 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4775 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1763 u106 106),(R Z5522 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),Z6190,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z6900 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7155 u104 104),(R u65 Z130 65)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨Z2015,(R Z5765 u36 36),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6448,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4164 u42 42) u106 106),Z7354,(R u1 Z408 1)⟩,⟨(R u92 Z1330 92),(R Z5231 u84 84),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2242,Z5902,Z2242,Z2242⟩,⟨Z3079,Z6615,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z648 79),Z4538,(R Z7781 u104 104),(R u79 Z648 79)⟩,⟨Z1519,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6075 u70 70) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6753,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4815,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1812,Z5562,Z1812,Z1812⟩,⟨Z2594,Z6219,Z2594,Z2594⟩,⟨Z3560,(R Z6935 u70 70),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R Z7009 u70 70) u104 104),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),(R (R Z4867 u36 36) u126 126),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,(R (R Z5634 u42 42) u106 106),Z1871,Z1871⟩,⟨(R Z2670 u36 36),(R Z6266 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7218,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5165 u42 42) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2052 u36 36),Z5792,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2912,Z6532,Z2912,Z2912⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4255 u86 86),(R Z7471 u104 104),(R (R Z483 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z5277 u84 84),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2301,Z5988,Z2301,Z2301⟩,⟨(R u63 Z3127 63),Z6660,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4624 u42 42) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1629 u28 28),(R Z5394 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2501 u104 104),Z6128,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3325,Z6792,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,Z7053,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5059 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z5715 u36 36),Z1919,Z1919⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨Z273,Z3878,Z7256,Z273⟩,⟨Z1286,(R (R Z5194 u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z5824,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,Z6559,Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4342 u42 42) u106 106),Z7693,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,(R Z5308 u84 84),Z1482,Z1482⟩,⟨Z2343,Z6018,Z2343,Z2343⟩,⟨(R Z3201 u54 54),Z6700,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4751 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5436 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6155,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z6875,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,Z7119,(R u1 Z101 1)⟩,⟨Z1063,Z5088,Z1063,Z1063⟩,⟨(R u118 Z1956 118),(R Z5753 u36 36),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6412,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z349,(R (R Z4024 u42 42) u106 106),Z7304,Z349⟩,⟨(R u92 Z1318 92),(R Z5210 u84 84),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2218,(R (R (R Z5851 u42 42) u106 106) u126 126),Z2218,Z2218⟩,⟨(R u63 Z3037 63),Z6591,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4474 u36 36),Z7724,(R u92 (R u76 Z608 76) 92)⟩,⟨Z1507,(R Z5336 u86 86),Z1507,Z1507⟩,⟨(R Z2370 u42 42),(R Z6044 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3255 127),Z6732,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R (R Z5535 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2550 49),Z6196,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z6909 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3762,Z7171,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R Z5138 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R (R (R Z5769 u36 36) u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6499,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4186 u126 126),(R Z7380 u104 104),(R u1 Z424 1)⟩,⟨Z1334,(R (R Z5248 u36 36) u84 84),Z1334,Z1334⟩,⟨(R (R Z2265 u12 12) u42 42),Z5918,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3094 u28 28),Z6627,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4560 u36 36),(R Z7824 u104 104),(R u79 Z659 79)⟩,⟨Z1532,(R (R Z5374 u36 36) u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6082 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z6759,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4820,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z5568 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6224,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z6943 u70 70),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z6984 u70 70),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4849 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1853,Z5574,Z1853,Z1853⟩,⟨(R u113 Z2624 113),Z6242,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z174,Z3773,(R Z7181 u104 104),Z174⟩,⟨Z1171,(R Z5149 u36 36),Z1171,Z1171⟩,⟨Z2032,(R Z5774 u36 36),Z2032,Z2032⟩,⟨Z2865,(R Z6508 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z441 65),(R Z4206 u84 84),(R Z7416 u104 104),(R u65 Z441 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5261 u42 42) u84 84) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2274,Z5951,Z2274,Z2274⟩,⟨(R u92 Z3107 92),(R Z6635 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z689,(R Z4570 u36 36),Z689,Z689⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5379 u36 36) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2465,(R Z6091 u70 70),Z2465,Z2465⟩,⟨(R u127 Z3297 127),Z6768,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7027 u70 70),(R u65 Z29 65)⟩,⟨Z925,Z4878,Z925,Z925⟩,⟨Z1892,(R (R Z5671 u36 36) u126 126),Z1892,Z1892⟩,⟨Z2679,Z6276,Z2679,Z2679⟩⟩,⟨⟨(R Z244 u70 70),Z3849,Z7239,(R Z244 u70 70)⟩,⟨Z1248,(R (R Z5173 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2095,(R (R (R Z5801 u42 42) u106 106) u126 126),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,(R Z4266 u86 86),Z7587,Z491⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5282 u84 84),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4652 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R (R (R (R Z5402 u42 42) u86 86) u106 106) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,Z6817,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,Z7071,(R u65 Z64 65)⟩,⟨Z986,(R (R (R Z5066 u42 42) u84 84) u106 106),Z986,Z986⟩,⟨Z1925,Z5721,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6323 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R Z7273 u104 104),(R u15 Z318 15)⟩,⟨Z1295,(R (R Z5199 u84 84) u86 86),Z1295,Z1295⟩,⟨Z2191,(R (R Z5840 u42 42) u106 106),Z2191,Z2191⟩,⟨(R Z2990 u42 42),Z6571,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4406,Z7708,(R u79 Z557 79)⟩,⟨Z1495,(R Z5315 u86 86),Z1495,Z1495⟩,⟨Z2350,(R Z6030 u70 70),Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R Z6715 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4760,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5466 u36 36) u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2534 113),Z6167,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z6886 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7125,(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R Z5105 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R Z5758 u36 36),Z1978,Z1978⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨(R Z374 u24 24),Z4134,Z7344,(R Z374 u24 24)⟩,⟨Z1323,(R Z5223 u84 84),Z1323,Z1323⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6603 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4498,(R Z7734 u104 104),Z618⟩,⟨Z1512,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1512,Z1512⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6062 u70 70),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R Z6741 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4789 u36 36) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z5545 u36 36),Z1798,Z1798⟩,⟨(R u113 Z2571 113),(R Z6207 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3531,(R Z6916 u70 70),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z6988 u70 70),(R u1 Z15 1)⟩,⟨Z885,(R Z4860 u36 36),Z885,Z885⟩,⟨Z1860,(R (R Z5601 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u113 Z2635 113),Z6254,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3799,Z7191,(R u76 Z185 76)⟩,⟨(R u88 Z1218 88),(R Z5154 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2039,(R Z5779 u36 36),Z2039,Z2039⟩,⟨(R Z2884 u24 24),Z6515,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4225 u42 42) u84 84) u106 106),Z7436,(R u65 Z450 65)⟩,⟨(R u92 Z1375 92),(R (R Z5269 u36 36) u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u76 Z2278 76),Z5960,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u92 Z3112 92),(R Z6643 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z695,(R (R Z4586 u36 36) u126 126),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5383 u42 42) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2472,(R Z6100 u70 70),Z2472,Z2472⟩,⟨(R Z3316 u126 126),Z6775,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7042,Z35⟩,⟨Z937,(R (R Z4885 u42 42) u106 106),Z937,Z937⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨Z2690,Z6284,Z2690,Z2690⟩⟩,⟨⟨Z262,Z3864,Z7244,Z262⟩,⟨Z1267,(R (R (R Z5177 u42 42) u106 106) u126 126),Z1267,Z1267⟩,⟨(R Z2107 u42 42),(R (R Z5817 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2952 113),Z6547,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4286 u42 42) u86 86) u106 106),(R Z7614 u104 104),(R Z510 u106 106)⟩,⟨Z1452,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1452,Z1452⟩,⟨Z2329,(R Z6004 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6680,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4660 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5414 u86 86) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6143 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z6832 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7096,(R u65 Z71 65)⟩,⟨Z1032,(R Z5074 u86 86),Z1032,Z1032⟩,⟨Z1931,(R (R Z5734 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6332,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,Z7284,(R u79 Z334 79)⟩,⟨Z1305,(R (R Z5203 u84 84) u86 86),Z1305,Z1305⟩,⟨Z2203,(R (R Z5844 u42 42) u106 106),Z2203,Z2203⟩,⟨(R (R Z3014 u106 106) u126 126),Z6579,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4430 u36 36),(R Z7714 u104 104),(R u76 Z600 76)⟩,⟨Z1500,(R Z5328 u86 86),Z1500,Z1500⟩,⟨Z2357,(R Z6035 u70 70),Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R Z6721 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4768 u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1760 u106 106),Z5510,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2538 113),Z6175,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R Z6894 u70 70) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,Z7144,(R u65 Z127 65)⟩,⟨Z1084,(R Z5114 u126 126),Z1084,Z1084⟩,⟨Z1990,(R Z5762 u36 36),Z1990,Z1990⟩,⟨(R u63 Z2823 63),Z6439,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4150 u36 36),Z7349,(R u88 Z396 88)⟩,⟨(R u92 Z1327 92),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2238,Z5886,Z2238,Z2238⟩,⟨Z3068,Z6610,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4526 u42 42) u106 106),(R Z7750 u104 104),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5362 u86 86) u126 126),Z1516,Z1516⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6068 u70 70),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3265 63),Z6748,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4795 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1808,(R (R Z5550 u36 36) u126 126),Z1808,Z1808⟩,⟨(R u113 Z2575 113),Z6214,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,(R Z6922 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z6994 u70 70) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4864 u36 36),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1867 u104 104),(R (R Z5625 u42 42) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2656,Z6260,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7199,(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5159,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2046,(R (R Z5789 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u118 Z2896 118),Z6523,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4244 u84 84),Z7441,(R Z480 u12 12)⟩,⟨(R u92 Z1421 92),(R (R Z5274 u36 36) u84 84),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u76 Z2288 76),Z5968,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u92 Z3117 92),Z6654,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z710,Z4610,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2479,Z6111,Z2479,Z2479⟩,⟨Z3320,Z6783,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7048,(R u1 Z39 1)⟩,⟨Z961,Z4890,Z961,Z961⟩,⟨Z1911,(R Z5711 u36 36),Z1911,Z1911⟩,⟨(R Z2697 u84 84),Z6300,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z270,Z3874,(R Z7250 u104 104),Z270⟩,⟨Z1282,(R Z5186 u126 126),Z1282,Z1282⟩,⟨Z2122,(R (R Z5821 u42 42) u106 106),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6555,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4306 u86 86),Z7689,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1479,Z1479⟩,⟨Z2340,Z6012,Z2340,Z2340⟩,⟨Z3196,Z6691,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),Z4676,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z6150,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z6841 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7104,(R u1 Z90 1)⟩,⟨Z1046,(R Z5083 u86 86),Z1046,Z1046⟩,⟨Z1939,Z5738,Z1939,Z1939⟩,⟨(R u118 Z2782 118),Z6348,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4010 u36 36),Z7291,(R u79 Z343 79)⟩,⟨(R u92 Z1315 92),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2214,(R (R Z5848 u42 42) u106 106),Z2214,Z2214⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4454,Z7719,(R u92 (R u76 Z605 76) 92)⟩,⟨Z1504,(R Z5332 u86 86),Z1504,Z1504⟩,⟨Z2364,(R Z6040 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6728 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4776 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5525 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6192,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,(R Z6901 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7157 u104 104),Z139⟩,⟨(R Z1153 u24 24),(R Z5128 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5766 u36 36),Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6494,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R Z7355 u104 104),(R u1 Z414 1)⟩,⟨Z1331,(R Z5232 u84 84),Z1331,Z1331⟩,⟨Z2248,Z5903,Z2248,Z2248⟩,⟨Z3082,Z6616,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4542,(R Z7799 u104 104),(R u79 Z656 79)⟩,⟨Z1520,(R Z5369 u86 86),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6076 u70 70) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z6754,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4816 u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1813,Z5563,Z1813,Z1813⟩,⟨(R u49 Z2595 49),Z6220,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R (R Z6939 u70 70) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7012 u70 70),(R u65 Z25 65)⟩,⟨(R Z915 u86 86),(R (R Z4869 u42 42) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1873,(R Z5653 u36 36),Z1873,Z1873⟩,⟨(R Z2671 u36 36),(R Z6268 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7220 u104 104),(R u65 Z233 65)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R Z2053 u36 36),(R (R Z5796 u42 42) u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2920 49),Z6535,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4258 u86 86),Z7578,(R Z484 u42 42)⟩,⟨(R u92 Z1427 92),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2302,Z5990,Z2302,Z2302⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,Z4628,Z720,Z720⟩,⟨(R Z1630 u24 24),(R (R (R Z5397 u42 42) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2502 u104 104),Z6130,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3326,Z6807,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7057,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5061 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R (R Z5716 u36 36) u126 126),Z1920,Z1920⟩,⟨(R u49 Z2712 49),Z6311,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z300,Z3879,Z7264,Z300⟩,⟨Z1287,(R (R Z5195 u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z5825,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,Z6560,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4344 u42 42) u106 106),Z7694,(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5309 u84 84) u126 126),Z1491,Z1491⟩,⟨Z2344,Z6019,Z2344,Z2344⟩,⟨(R Z3203 u54 54),Z6707,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4752 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5447 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6156,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z6878,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,Z7120,(R u1 Z102 1)⟩,⟨Z1064,(R (R Z5095 u42 42) u106 106),Z1064,Z1064⟩,⟨(R u118 Z1958 118),(R (R (R Z5754 u36 36) u42 42) u106 106),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6416,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z353,Z4034,Z7306,Z353⟩,⟨Z1319,(R Z5211 u84 84),Z1319,Z1319⟩,⟨Z2219,(R (R (R Z5852 u42 42) u106 106) u126 126),Z2219,Z2219⟩,⟨(R u127 Z3045 127),Z6592,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4482,Z7726,(R u76 Z609 76)⟩,⟨Z1508,(R Z5337 u86 86),Z1508,Z1508⟩,⟨Z2376,(R Z6050 u70 70),Z2376,Z2376⟩,⟨(R u127 Z3256 127),Z6733,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4781 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5541 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2551 49),Z6199,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R (R Z6910 u70 70) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,Z7173,(R Z164 u36 36)⟩,⟨(R u88 Z1159 88),(R (R Z5141 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R (R (R Z5770 u36 36) u42 42) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6500,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4190 u84 84) u86 86),Z7389,(R u1 Z426 1)⟩,⟨Z1339,(R Z5249 u84 84),Z1339,Z1339⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z5922,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R Z3096 u28 28),Z6628,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4562 u36 36) u42 42) u106 106),(R Z7829 u104 104),(R u79 Z660 79)⟩,⟨Z1538,(R (R (R (R Z5375 u36 36) u42 42) u86 86) u106 106),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6083 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z6760,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4822,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1846,(R (R Z5569 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u49 Z2610 49),Z6231,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z6960 u70 70),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R (R Z6985 u70 70) u104 104),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4852 u42 42) u106 106),Z864,Z864⟩,⟨Z1854,Z5581,Z1854,Z1854⟩,⟨(R u113 Z2632 113),Z6244,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3774,Z7183,(R u76 Z176 76)⟩,⟨Z1181,(R (R (R Z5150 u36 36) u42 42) u106 106),Z1181,Z1181⟩,⟨Z2033,(R Z5775 u36 36),Z2033,Z2033⟩,⟨(R Z2880 u54 54),Z6511,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4210 u84 84),Z7422,(R u65 Z446 65)⟩,⟨(R u92 Z1369 92),(R Z5264 u84 84),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u76 Z2275 76),(R Z5955 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,(R Z6636 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z690,(R Z4574 u36 36),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2468,(R Z6092 u70 70),Z2468,Z2468⟩,⟨(R u127 Z3298 127),Z6769,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7031 u70 70),(R u65 Z30 65)⟩,⟨Z926,Z4879,Z926,Z926⟩,⟨Z1893,(R (R Z5688 u42 42) u106 106),Z1893,Z1893⟩,⟨Z2681,Z6278,Z2681,Z2681⟩⟩,⟨⟨Z250,Z3854,Z7240,Z250⟩,⟨Z1259,(R (R Z5174 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2096,Z5803,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6543 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4270 u86 86),Z7596,(R u76 Z496 76)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨Z2326,Z5999,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4654 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5408 u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2510 49),Z6138,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R Z7075 u104 104),(R u65 Z65 65)⟩,⟨Z1023,(R Z5069 u84 84),Z1023,Z1023⟩,⟨Z1926,(R (R Z5725 u42 42) u106 106),Z1926,Z1926⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6324 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R Z7274 u104 104),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5200 u84 84) u86 86),Z1296,Z1296⟩,⟨Z2193,(R (R Z5841 u42 42) u106 106),Z2193,Z2193⟩,⟨(R Z2991 u42 42),Z6572,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4418 u126 126),Z7709,(R u76 Z593 76)⟩,⟨Z1496,(R (R Z5317 u36 36) u86 86),Z1496,Z1496⟩,⟨Z2351,(R Z6031 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3242 63),(R Z6716 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4761 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u42 42),(R (R Z5489 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R Z6888 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7127,(R u65 Z117 65)⟩,⟨Z1075,(R (R Z5108 u42 42) u106 106),Z1075,Z1075⟩,⟨Z1983,(R Z5759 u36 36),Z1983,Z1983⟩,⟨(R u63 Z2814 63),Z6430,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4138,(R Z7346 u104 104),(R Z377 u24 24)⟩,⟨Z1324,(R Z5224 u84 84),Z1324,Z1324⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z6604 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4510 u126 126),(R Z7741 u104 104),(R u15 Z621 15)⟩,⟨Z1513,(R (R Z5353 u36 36) u86 86),Z1513,Z1513⟩,⟨(R Z2396 u106 106),(R Z6063 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3261 127),Z6744,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4790 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1799,(R Z5546 u36 36),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6208 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3536,(R Z6917 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z6989 u70 70),(R u1 Z18 1)⟩,⟨Z887,(R (R (R Z4861 u36 36) u42 42) u106 106),Z887,Z887⟩,⟨Z1864,(R Z5607 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2636 113),Z6255,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3800,(R Z7195 u104 104),(R Z190 u84 84)⟩,⟨(R u88 Z1228 88),(R Z5155 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2040,(R Z5783 u36 36),Z2040,Z2040⟩,⟨(R u118 Z2886 118),Z6516,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z7437 u104 104),(R u65 Z452 65)⟩,⟨(R u92 Z1376 92),(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2285,Z5963,Z2285,Z2285⟩,⟨(R u92 Z3113 92),(R Z6644 u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z703,(R (R Z4593 u42 42) u106 106),Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5384 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2475,Z6104,Z2475,Z2475⟩,⟨Z3317,Z6778,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7043,(R u1 Z36 1)⟩,⟨Z940,(R (R Z4886 u42 42) u106 106),Z940,Z940⟩,⟨Z1899,(R Z5708 u36 36),Z1899,Z1899⟩,⟨Z2694,Z6290,Z2694,Z2694⟩⟩,⟨⟨Z263,Z3866,Z7245,Z263⟩,⟨Z1268,Z5178,Z1268,Z1268⟩,⟨(R Z2108 u42 42),(R (R Z5818 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4288 u42 42) u86 86) u106 106),(R Z7617 u104 104),(R u15 Z524 15)⟩,⟨Z1470,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1470,Z1470⟩,⟨Z2330,Z6008,Z2330,Z2330⟩,⟨(R Z3175 u126 126),Z6686,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4664 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5417 u86 86) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6144 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3376,Z6835,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3704,Z7097,(R Z87 u70 70)⟩,⟨Z1037,(R Z5077 u86 86),Z1037,Z1037⟩,⟨Z1933,(R (R Z5735 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6336,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3982 u84 84),Z7286,(R u79 Z335 79)⟩,⟨Z1306,(R (R Z5204 u84 84) u86 86),Z1306,Z1306⟩,⟨Z2204,(R (R Z5845 u42 42) u106 106),Z2204,Z2204⟩,⟨(R Z3015 u106 106),Z6580,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4432 u36 36),(R Z7715 u104 104),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1501,(R Z5329 u86 86),Z1501,Z1501⟩,⟨Z2358,(R Z6036 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z6723 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4770 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1761,(R Z5511 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2540 113),Z6176,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z6896 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z7151,(R u65 Z128 65)⟩,⟨Z1093,Z5115,Z1093,Z1093⟩,⟨Z2001,(R Z5763 u36 36),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4158,Z7350,(R (R Z401 u70 70) u104 104)⟩,⟨(R u92 Z1328 92),(R Z5229 u84 84),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2240,Z5890,Z2240,Z2240⟩,⟨Z3071,Z6611,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4528 u42 42) u106 106),(R Z7751 u104 104),(R u79 Z646 79)⟩,⟨Z1517,(R (R Z5363 u36 36) u86 86),Z1517,Z1517⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6071 u70 70),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3266 63),Z6749,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4798 u86 86) u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1809,(R (R Z5552 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z6215,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3543,(R Z6929 u70 70),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z6997 u70 70),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4865 u36 36),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1869 u104 104),(R (R Z5632 u42 42) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2665,Z6262,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z201 1),Z3830,Z7216,(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5160,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2050,Z5790,Z2050,Z2050⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6524,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4246 u84 84),Z7443,(R (R Z481 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R Z5275 u36 36) u84 84),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R Z2289 u106 106),Z5972,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3118,Z6656,Z3118,Z3118⟩⟩,⟨⟨Z716,(R (R Z4621 u42 42) u106 106),Z716,Z716⟩,⟨Z1606,(R Z5391 u86 86),Z1606,Z1606⟩,⟨Z2492,Z6112,Z2492,Z2492⟩,⟨Z3321,(R Z6786 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7050,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4891,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,(R Z5712 u36 36),Z1912,Z1912⟩,⟨(R Z2698 u84 84),Z6306,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z271,Z3875,Z7251,Z271⟩,⟨Z1283,(R Z5189 u126 126),Z1283,Z1283⟩,⟨Z2125,(R (R (R Z5822 u42 42) u106 106) u126 126),Z2125,Z2125⟩,⟨Z2961,Z6556,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4310 u86 86) u126 126),(R Z7690 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,(R (R (R (R Z5297 u42 42) u84 84) u106 106) u126 126),Z1480,Z1480⟩,⟨Z2341,Z6015,Z2341,Z2341⟩,⟨(R Z3199 u54 54),Z6692,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z741 15),Z4694,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5421 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z6151,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6866 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,Z7106,(R u1 Z91 1)⟩,⟨Z1048,(R Z5084 u86 86),Z1048,Z1048⟩,⟨Z1942,Z5739,Z1942,Z1942⟩,⟨(R u118 Z2791 118),Z6408,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4012 u36 36),Z7294,(R u79 Z344 79)⟩,⟨(R u92 Z1316 92),(R Z5208 u84 84),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2215,(R (R (R Z5849 u42 42) u106 106) u126 126),Z2215,Z2215⟩,⟨(R u63 Z3024 63),Z6587,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4466 u126 126),Z7720,(R u76 Z606 76)⟩,⟨Z1505,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1505,Z1505⟩,⟨Z2368,(R Z6042 u70 70),Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z6730 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R Z5531 u126 126),Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z6194,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z6906 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7163,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5131 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,(R (R Z5767 u36 36) u126 126),Z2019,Z2019⟩,⟨(R u127 Z2841 127),Z6495,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4174,Z7361,(R u1 Z415 1)⟩,⟨Z1332,(R (R Z5234 u84 84) u126 126),Z1332,Z1332⟩,⟨(R (R Z2263 u36 36) u42 42),Z5911,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3085,Z6619,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R Z4550 u126 126),(R Z7800 u104 104),(R u79 Z657 79)⟩,⟨Z1527,(R (R Z5372 u86 86) u126 126),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6756,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4818,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R Z5566 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2596 49),Z6222,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,(R Z6941 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7018 u70 70) u104 104),(R u65 Z26 65)⟩,⟨Z917,Z4870,Z917,Z917⟩,⟨Z1885,(R (R Z5656 u42 42) u106 106),Z1885,Z1885⟩,⟨(R Z2672 u36 36),Z6270,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7224,(R u65 Z237 65)⟩,⟨Z1236,Z5167,Z1236,Z1236⟩,⟨(R Z2055 u36 36),(R (R Z5797 u42 42) u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4259 u86 86),(R Z7581 u104 104),(R (R Z485 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5279 u84 84),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2303,Z5991,Z2303,Z2303⟩,⟨(R u63 Z3136 63),Z6664,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4634,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5398 u42 42) u86 86) u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2503,Z6131,Z2503,Z2503⟩,⟨Z3327,Z6808,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7058,(R u1 Z44 1)⟩,⟨Z973,(R Z5062 u84 84),Z973,Z973⟩,⟨Z1922,Z5717,Z1922,Z1922⟩,⟨(R u49 Z2717 49),Z6312,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7265 u104 104),(R u15 Z308 15)⟩,⟨Z1288,(R (R Z5196 u84 84) u86 86),Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z5828,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,Z6566,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4374,Z7696,(R u79 Z551 79)⟩,⟨Z1492,(R Z5310 u84 84),Z1492,Z1492⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6708,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4754,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5457 u42 42) u106 106),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2531 113),Z6159,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z6882,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R Z7121 u104 104),(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),Z5102,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1967 118),(R Z5755 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6420,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z357,Z4040,Z7321,Z357⟩,⟨Z1320,(R (R Z5212 u36 36) u84 84),Z1320,Z1320⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u127 Z3049 127),Z6599,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4486 u42 42) u106 106),Z7727,(R u92 (R u76 Z610 76) 92)⟩,⟨Z1509,(R (R Z5339 u86 86) u126 126),Z1509,Z1509⟩,⟨Z2378,(R Z6052 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z6735,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4782 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5542 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6200,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3505,(R Z6912 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3764,Z7175,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),Z5144,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R (R (R Z5771 u36 36) u42 42) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6503,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4191 u84 84) u86 86),Z7392,(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u36 36),Z5923,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3099,(R Z6631 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z669,(R (R (R Z4564 u36 36) u42 42) u106 106),(R Z7831 u104 104),Z669⟩,⟨(R Z1547 u86 86),(R (R Z5376 u36 36) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6084 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6763,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4823,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1847,(R (R Z5570 u42 42) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2621 113),Z6232,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3594,(R Z6970 u70 70),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z6986 u70 70),(R u1 Z8 1)⟩,⟨Z875,Z4855,Z875,Z875⟩,⟨Z1858,Z5587,Z1858,Z1858⟩,⟨(R u113 Z2633 113),Z6250,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3793,Z7184,(R u76 Z178 76)⟩,⟨(R u88 Z1216 88),(R Z5152 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2034,(R Z5776 u36 36),Z2034,Z2034⟩,⟨(R (R Z2881 u24 24) u54 54),Z6512,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4214 u36 36) u84 84),Z7434,(R u65 Z447 65)⟩,⟨(R u92 Z1370 92),(R (R Z5267 u84 84) u126 126),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2276,(R Z5956 u70 70),Z2276,Z2276⟩,⟨(R u92 Z3110 92),(R Z6639 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z691,(R Z4576 u36 36),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2469,(R Z6098 u70 70),Z2469,Z2469⟩,⟨(R u127 Z3299 127),(R Z6772 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7037,(R u65 Z32 65)⟩,⟨Z934,(R (R Z4883 u42 42) u106 106),Z934,Z934⟩,⟨Z1894,(R (R Z5689 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2684,Z6280,Z2684,Z2684⟩⟩,⟨⟨Z255,Z3860,(R Z7241 u104 104),Z255⟩,⟨Z1260,(R (R Z5175 u42 42) u106 106),Z1260,Z1260⟩,⟨(R Z2104 u42 42),Z5807,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6544 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4274 u36 36) u86 86),Z7604,(R u76 Z497 76)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5288 u84 84),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2327,Z6000,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6675,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4656 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z5411 u86 86) u126 126),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2514 49),Z6139,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6830,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,Z7079,(R u65 Z69 65)⟩,⟨Z1025,(R Z5070 u84 84),Z1025,Z1025⟩,⟨Z1928,(R (R Z5732 u42 42) u106 106),Z1928,Z1928⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6328,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R Z7275 u104 104),(R u79 Z328 79)⟩,⟨Z1297,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1297,Z1297⟩,⟨Z2197,(R (R (R Z5842 u42 42) u106 106) u126 126),Z2197,Z2197⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6575 u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4422,(R Z7712 u104 104),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1497,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1497,Z1497⟩,⟨Z2352,(R Z6032 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3244 63),(R Z6718 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4764,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1751,(R (R (R Z5493 u42 42) u106 106) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2536 113),Z6170,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R Z6890 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,Z7134,(R u65 Z118 65)⟩,⟨Z1081,Z5111,Z1081,Z1081⟩,⟨Z1984,(R (R Z5760 u36 36) u126 126),Z1984,Z1984⟩,⟨(R u63 Z2815 63),Z6432,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4142,Z7347,(R Z378 u24 24)⟩,⟨(R u92 Z1325 92),(R (R Z5225 u36 36) u84 84),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2236,Z5874,Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4514 u36 36),Z7744,(R u15 Z622 15)⟩,⟨Z1514,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1514,Z1514⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6064 u70 70),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3263 127),Z6745,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4791 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R Z5547 u36 36),Z1800,Z1800⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6211,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3538,(R Z6919 u70 70),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z6991 u70 70),(R u65 Z19 65)⟩,⟨Z888,(R Z4862 u36 36),Z888,Z888⟩,⟨(R Z1865 u104 104),(R Z5608 u36 36),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3823,Z7197,Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5156 u36 36) u126 126),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2044,(R Z5784 u36 36),Z2044,Z2044⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6520,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z455,(R Z4234 u84 84),Z7439,Z455⟩,⟨Z1381,(R (R Z5272 u36 36) u84 84),Z1381,Z1381⟩,⟨(R u76 Z2286 76),Z5964,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u92 Z3115 92),(R Z6651 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z704,(R (R Z4596 u42 42) u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5386 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,Z6106,Z2477,Z2477⟩,⟨Z3318,Z6780,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7044,(R u1 Z37 1)⟩,⟨Z941,(R (R Z4887 u42 42) u106 106),Z941,Z941⟩,⟨Z1901,(R Z5709 u36 36),Z1901,Z1901⟩,⟨(R Z2695 u84 84),Z6291,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z267,Z3868,Z7247,Z267⟩,⟨Z1273,Z5179,Z1273,Z1273⟩,⟨Z2109,(R (R Z5819 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6551,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4294 u86 86),Z7631,(R u15 Z531 15)⟩,⟨Z1471,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1471,Z1471⟩,⟨Z2331,Z6010,Z2331,Z2331⟩,⟨Z3183,Z6687,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4668 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z6836,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7098,Z88⟩,⟨Z1038,(R (R Z5078 u36 36) u86 86),Z1038,Z1038⟩,⟨Z1935,(R (R Z5736 u42 42) u106 106),Z1935,Z1935⟩,⟨(R u113 Z2744 113),Z6339,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,Z7287,(R u79 Z340 79)⟩,⟨Z1307,(R (R Z5205 u84 84) u86 86),Z1307,Z1307⟩,⟨Z2210,(R (R (R Z5846 u42 42) u106 106) u126 126),Z2210,Z2210⟩,⟨(R (R Z3016 u106 106) u126 126),Z6582,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4444 u42 42) u106 106),(R Z7717 u104 104),(R u76 Z602 76)⟩,⟨Z1502,(R (R Z5330 u36 36) u86 86),Z1502,Z1502⟩,⟨Z2362,(R Z6038 u70 70),Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4774 u36 36) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1762 u106 106),(R (R Z5514 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z6184,Z2541,Z2541⟩,⟨Z3488,(R Z6898 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7154 u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5120 u42 42) u106 106),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2002,(R Z5764 u36 36),Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z6446,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,(R (R Z4162 u42 42) u106 106),Z7352,Z406⟩,⟨(R u92 Z1329 92),(R Z5230 u84 84),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2241,Z5895,Z2241,Z2241⟩,⟨Z3073,Z6612,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4534,Z7767,(R u79 Z647 79)⟩,⟨Z1518,(R Z5365 u86 86),Z1518,Z1518⟩,⟨Z2401,(R Z6072 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z6751,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4806 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1810,(R (R Z5559 u42 42) u106 106),Z1810,Z1810⟩,⟨(R u113 Z2577 113),Z6216,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R Z6931 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z6998 u70 70),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4866 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1870 u104 104),(R (R Z5633 u42 42) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2668 u36 36),Z6264,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,Z7217,(R u1 Z213 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5161,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2051 u36 36),Z5791,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6531,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4250 u84 84) u126 126),(R Z7470 u104 104),(R (R Z482 u12 12) u42 42)⟩,⟨(R u92 Z1424 92),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2300,Z5980,Z2300,Z2300⟩,⟨Z3124,Z6659,Z3124,Z3124⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4622 u42 42) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5393 u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2493,Z6120,Z2493,Z2493⟩,⟨Z3324,Z6790,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7052,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R (R Z5057 u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1918,(R Z5713 u36 36),Z1918,Z1918⟩,⟨(R Z2699 u84 84),Z6308,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z272,Z3876,Z7254,Z272⟩,⟨Z1285,(R (R Z5193 u84 84) u86 86),Z1285,Z1285⟩,⟨(R Z2130 u106 106),Z5823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z6558,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4332 u36 36),Z7692,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,(R Z5307 u84 84),Z1481,Z1481⟩,⟨Z2342,Z6016,Z2342,Z2342⟩,⟨Z3200,Z6699,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4718 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5424 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6152,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z6868 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7118,(R u1 Z92 1)⟩,⟨Z1049,(R (R Z5087 u86 86) u126 126),Z1049,Z1049⟩,⟨Z1955,(R Z5749 u126 126),Z1955,Z1955⟩,⟨(R (R u118 Z2800 118) u126 126),Z6410,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4022 u42 42) u106 106),Z7296,(R u79 Z346 79)⟩,⟨(R u92 Z1317 92),(R Z5209 u84 84),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2217,(R (R Z5850 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4470,Z7723,(R u92 (R u76 Z607 76) 92)⟩,⟨Z1506,(R Z5335 u86 86),Z1506,Z1506⟩,⟨(R Z2369 u42 42),(R Z6043 u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3254 127),Z6731,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4778 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5532 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6195,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z6907 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,Z7166,(R Z162 u12 12)⟩,⟨(R u88 Z1156 88),(R Z5137 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R (R (R Z5768 u36 36) u42 42) u106 106),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6496,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4178,(R Z7378 u104 104),(R u1 Z421 1)⟩,⟨Z1333,(R (R Z5237 u36 36) u84 84),Z1333,Z1333⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z5915,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3088,Z6620,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z658 79),(R Z4554 u36 36),(R Z7802 u104 104),(R u79 Z658 79)⟩,⟨Z1529,(R (R Z5373 u36 36) u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6757 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4819 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R (R Z5567 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6223,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z6942 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7019 u70 70) u104 104),(R u65 Z27 65)⟩,⟨Z922,(R (R Z4876 u42 42) u106 106),Z922,Z922⟩,⟨Z1886,(R Z5662 u126 126),Z1886,Z1886⟩,⟨(R Z2673 u36 36),Z6272,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z7226,(R u65 Z238 65)⟩,⟨Z1238,Z5168,Z1238,Z1238⟩,⟨(R Z2056 u36 36),(R (R Z5798 u42 42) u106 106),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2929 49),Z6538,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4262 u86 86),Z7583,(R u76 Z486 76)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z5280 u84 84),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2317,Z5992,Z2317,Z2317⟩,⟨(R u63 Z3138 63),Z6670,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4636,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R (R Z5399 u42 42) u86 86) u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R Z2504 u104 104),Z6132,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R Z6811 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7061 u104 104),(R u1 Z45 1)⟩,⟨Z974,(R (R Z5063 u36 36) u84 84),Z974,Z974⟩,⟨Z1923,(R (R Z5718 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6316,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7269,(R u15 Z309 15)⟩,⟨Z1293,(R (R Z5197 u84 84) u86 86),Z1293,Z1293⟩,⟨Z2135,(R (R Z5838 u42 42) u106 106),Z2135,Z2135⟩,⟨(R Z2986 u42 42),Z6567,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4384 u36 36),Z7701,(R u79 Z555 79)⟩,⟨Z1493,(R Z5313 u86 86),Z1493,Z1493⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z6713 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4757,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5463 u126 126),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2532 113),Z6160,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z6884 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,Z7123,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z5103,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5756 u36 36),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6423 u104 104),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z366,(R Z4122 u84 84),Z7331,Z366⟩,⟨Z1321,(R Z5213 u84 84),Z1321,Z1321⟩,⟨Z2224,Z5855,Z2224,Z2224⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4488 u42 42) u106 106),Z7729,(R u92 (R u76 Z611 76) 92)⟩,⟨Z1510,(R Z5340 u86 86),Z1510,Z1510⟩,⟨Z2383,(R Z6058 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3258 127),Z6737,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4785 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1796,(R Z5543 u36 36),Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6203,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R Z6913 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3765,Z7177,(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R Z5147 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R (R (R Z5772 u36 36) u42 42) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6504,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),(R Z4198 u84 84),Z7396,(R u65 Z437 65)⟩,⟨(R Z1363 u28 28),(R (R Z5258 u36 36) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z5938,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u92 Z3101 92),(R Z6632 u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z671,(R Z4565 u36 36),Z671,Z671⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5377 u36 36) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6088 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6764,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4825 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R (R (R Z5571 u42 42) u106 106) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2622 113),Z6234,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,(R Z6982 u70 70),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33366 ok33366)
