import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 9002902895471056437256) (lf 57349)) (node (lf 999887088542466190) (lf 1116999920441557020) (lf 1098979471933669432) (lf 999887088542466190)) (node (lf 12685107357) (lf 8043591147639215128600) (lf 12685107357) (lf 12685107357)) (node (lf 876611) (lf 738665112055087112) (lf 876611) (lf 876611))) (node (node (lf 84122371432581) (lf 3244331) (lf 7305757411287486660628) (lf 84122371432581)) (node (lf 57727112224777) (lf 1008901984982138926) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 8265069172313467502620) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 1004400584578973734) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 3318163) (lf 8560118002699601379364) (lf 14161191059)) (node (lf 133602945179827) (lf 963883583041880142) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 819754091852234796) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780617) (lf 878297594512916496) (lf 8560118005998136262698) (lf 10805780617)) (node (lf 135801968320663) (lf 7527055287578597376016) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 9298239976024551850036) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 6936714436824497684488) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335431) (lf 2105593) (lf 6272631656766815633428) (lf 1335431)) (node (lf 303139) (lf 119857706909736) (lf 990895279363031100) (lf 303139)) (node (lf 1515681) (lf 8265069170114444247064) (lf 1515681) (lf 1515681)) (node (lf 8929278100447367282850) (lf 1044909887320743944) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3326259) (lf 8117459186528457113620) (lf 13624270987)) (node (lf 837765199679471754) (lf 981883685752750132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315497035) (lf 112155286667304) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 882798991828877354) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 9002902910864219226148) (lf 10182836931263069331460)) (node (lf 64324987412501) (lf 1080983770423492698) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007251) (lf 918836583665713196) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250566708) (lf 122608834936902) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12550627475) (lf 1116999919636250640) (lf 891806191956049962) (lf 12550627475)) (node (lf 66524279021593) (lf 9150503874056812068880) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398229021) (lf 8855365009061525962828) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 8560036922513145774088) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 7231871355800711905300) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 102265520603180) (lf 990899677409542212) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 918820090991149084) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 1004413777510744084) (lf 16443547813) (lf 16443547813))) (node (node (lf 112160656195716) (lf 3227973) (lf 6272640672762163413028) (lf 112160656195716)) (node (lf 61026049777679) (lf 1008913531129298998) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 1080962874132037672) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 1044957721042681906) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691192343) (lf 3506553) (lf 9002812839971183280166) (lf 3691192343)) (node (lf 103915996995733) (lf 7600743184681767469072) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269451923604) (lf 1135026961187029036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147479) (lf 122609640243282) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020239958036) (lf 878304192119652376) (lf 8560172053591711318066) (lf 10478164998020239958036)) (node (lf 67623924949035) (lf 9298239956233342550032) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 8043744299713359953998) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 7305712368694143107080) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 7305712375291212873748) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 138546786959395) (lf 9003056064037875679324) (lf 88859811120682653817520134)) (node (lf 7047012421) (lf 7527082315773431414812) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 1004406082002976804) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842263877932630150) (lf 3227987) (lf 765702103854563364) (lf 7600842263877932630150)) (node (lf 1974447) (lf 1116999922454822970) (lf 1974447) (lf 1974447)) (node (lf 925775) (lf 1135019264605519912) (lf 925775) (lf 925775)) (node (lf 16175194345) (lf 1004410481660166204) (lf 16175194345) (lf 16175194345))) (node (node (lf 31338296188949) (lf 3539327) (lf 8560181054193896308774) (lf 31338296188949)) (node (lf 9002839869819446395028) (lf 981863889644093456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761433) (lf 9150503893848021368884) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 6124985639985762959368) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 878297595318222876) (lf 8117450199120411656248) (lf 221199)) (node (lf 1126003273486450842) (lf 1080947480969150488) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778319) (lf 9298167937122211463254) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 7748479262460251439112) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 9002920909869565952008) (lf 155655)) (node (lf 2214797329) (lf 13086588968) (lf 882808888305942588) (lf 2214797329)) (node (lf 139100906021021) (lf 8264961083723387158552) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 1004403881100640264) (lf 1990885) (lf 1990885))) (node (node (lf 83572078723204) (lf 3391789) (lf 8560136008302017871892) (lf 83572078723204)) (node (lf 10920940896786378424328) (lf 1116999921649516590) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 129207314784459) (lf 8855419025868775440412) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355080093924) (lf 1004410480183771174) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161240211) (lf 3490145) (lf 7453331372673524531236) (lf 14161240211)) (node (lf 8929061900174174208146) (lf 1080977171206242382) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470404365078690807826) (lf 963869282075574316) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 107759388057668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 878301992559493136) (lf 8117414162626811232298) (lf 1269787)) (node (lf 1107986675685179542) (lf 7896017190651223769104) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855771) (lf 8265105215404137693238) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 7748371176069194350600) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7231862348601457147924) (lf 1597579)) (node (lf 1351843) (lf 131952334995496) (lf 1098981670956924988) (lf 1351843)) (node (lf 1597507) (lf 8265123213309972791320) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1098953083654496264) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537279627) (lf 3506487) (lf 8560199058696801173524) (lf 10537279627)) (node (lf 8633913991695749628042) (lf 1080962877555081268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755205) (lf 123151745122344) (lf 6241755205) (lf 6241755205)) (node (lf 68727060930605) (lf 1004423674591936554) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537312403) (lf 3457393) (lf 8560280132286187012132) (lf 10537312403)) (node (lf 31339638464533) (lf 1080987066810892384) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 981896874993221676) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 1004423676739420234) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698373275) (lf 878287699444989976) (lf 6936804531906789441586) (lf 14698373275)) (node (lf 136901614297269) (lf 8265069165716397735952) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057693) (lf 8265105227498765598796) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 6936741458422261956616) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1351813) (lf 3408153) (lf 6936741465019331723284) (lf 1351813)) (node (lf 98967120789636) (lf 113260637044780) (lf 8117477228414757322822) (lf 98967120789636)) (node (lf 5839118407) (lf 1116978477548240924) (lf 5839118407) (lf 5839118407)) (node (lf 7449944167) (lf 1004423673115541524) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723147) (lf 3162443) (lf 7231871364596804927524) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 1135014320695902262) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 1080963973643681832) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1004410481391730744) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 3375485) (lf 7453313359374526644262) (lf 10268893319)) (node (lf 103916265447589) (lf 9297843639466133225488) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 1117024657037197356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130803) (lf 1044957723861254236) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730843) (lf 963859940656201752) (lf 9002902918560800620594) (lf 121508719730843)) (node (lf 103916399648939) (lf 7526974227183351070744) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 9298140911126400680014) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067049149) (lf 6936804508817045258248) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 801722104780570644) (lf 13355901063)) (node (lf 1035927981531652258) (lf 810743601377476654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047012361) (lf 9297969746852769595420) (lf 7047012361) (lf 7047012361)) (node (lf 15503777959) (lf 1004411579561197604) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3359063) (lf 7231925407792333471780) (lf 9731956873)) (node (lf 1466419) (lf 927853684363739212) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 1135020364117164072) (lf 7583948817) (lf 7583948817)) (node (lf 7986913395) (lf 990895278490615868) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428900450345598984) (lf 107214597963811) (lf 8560280133385698639910) (lf 10330428900450345598984)) (node (lf 31339772796967) (lf 1134986279256391696) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843353) (lf 8265069185507607035956) (lf 1843353) (lf 1843353)) (node (lf 13872496543863466164280) (lf 6936642379230459625480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 778263) (lf 878301993364799516) (lf 8117459206319666413624) (lf 778263)) (node (lf 33539064504365) (lf 819738698689380376) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 9298239996915272777818) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 9002857859474782650376) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034785) (lf 9002956938666584981512) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 107214463729704) (lf 8560199080687033729084) (lf 10805813393)) (node (lf 1135011022429913244) (lf 8855274908481676066840) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3408175) (lf 7453367392674450538516) (lf 2885804043)) (node (lf 58827026571307) (lf 878301994975412276) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478226456770) (lf 9150593952646429409308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 1044926379995160614) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944596496403) (lf 3228003) (lf 846766897147379748) (lf 15944596496403)) (node (lf 31339638579237) (lf 1008923975214694486) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1116991671687872556) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867109) (lf 909835982755938374) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6107127827) (lf 927831143100301328) (lf 7305793452179133595690) (lf 6107127827)) (node (lf 31339772813337) (lf 9297969740255699828752) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 9298276005921082507318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 9002749773083725561864) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 3293443) (lf 8117306064141126238228) (lf 1089541)) (node (lf 1351717) (lf 138549404860456) (lf 891820485607211076) (lf 1351717)) (node (lf 680003) (lf 9298167903037351002136) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1004396185324437524) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758505093) (lf 3391803) (lf 8560235087493820203028) (lf 13758505093)) (node (lf 59927477723173) (lf 837769597188259894) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980293) (lf 927837185984806952) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630988) (lf 1004406082942500914) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268876933) (lf 3277173) (lf 9003056033251550101540) (lf 10268876933)) (node (lf 64325524299813) (lf 1135030264486920288) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810581) (lf 1135019264605519916) (lf 1810581) (lf 1810581)) (node (lf 16712114405) (lf 122609103372362) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069845) (lf 107212584615960) (lf 9002839868166017318962) (lf 51129237069845)) (node (lf 12416622745) (lf 8043744265628499492880) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441746460) (lf 8855419052257054507084) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727329366109) (lf 7748398197666958622728) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3522841) (lf 7748398204264028389396) (lf 1105927)) (node (lf 1026919682161262724) (lf 119857706909740) (lf 9003056051943247773766) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 927827290380140572) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927751) (lf 122605479493652) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 3293515) (lf 9002758795676143108132) (lf 9731956871)) (node (lf 11745419407) (lf 927848738104918074) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 981886979388424232) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1004418177973239864) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 3473789) (lf 9002839861568947552294) (lf 14429642899)) (node (lf 134702591025317) (lf 8043483056850111528976) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 9150395804158429397038) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 1099000919389798492) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684861589) (lf 1080971123154092056) (lf 9003001997752602951730) (lf 12684861589)) (node (lf 138001394393259) (lf 9150287705672744402968) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 9150666037728258162766) (lf 14832738461) (lf 14832738461)) (node (lf 1153060609606975708) (lf 7748461248061741924360) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1677795335) (lf 3326245) (lf 7305739396888977145876) (lf 1677795335)) (node (lf 31338833174565) (lf 837765199141748782) (lf 31338833174565) (lf 31338833174565)) (node (lf 860169) (lf 7600977378459460927516) (lf 860169) (lf 860169)) (node (lf 8121032807) (lf 990882084351082532) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 3359067) (lf 801730900873592868) (lf 1204243)) (node (lf 32439150206995) (lf 1008918473160097827) (lf 32439150206995) (lf 32439150206995)) (node (lf 7584096333) (lf 1117012562409111592) (lf 7584096333) (lf 7584096333)) (node (lf 7986896979) (lf 122608163848252) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268893321) (lf 878285499884830736) (lf 6936777505910978658346) (lf 10268893321)) (node (lf 93696104730989123407757334) (lf 927820693310373904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 8265105214304626065460) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 8117233999950018412552) (lf 16712130805) (lf 16712130805))) (node (node (lf 1319063) (lf 927848736091652124) (lf 909828287046959160) (lf 1319063)) (node (lf 68723570860077) (lf 1008889885857513496) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 9298276029010826690656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 8560172030501967134728) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1044909887589253128) (lf 1335429)) (node (lf 1319065) (lf 112161125400616) (lf 8560235109484052758588) (lf 1319065)) (node (lf 1548473) (lf 8265060162915189489688) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 945830694914506760) (lf 1925315) (lf 1925315))) (node (node (lf 1269899) (lf 3162419) (lf 882786898073387028) (lf 1269899)) (node (lf 58827831894059) (lf 918841538447507508) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 9298275991627431346204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1004400584847409194) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182728842672787832836) (lf 3178861) (lf 8560172045895129923620) (lf 10182728842672787832836)) (node (lf 33538661834773) (lf 1135024762163740739) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605092909203) (lf 1008906378532012076) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 1004423676470984774) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537361555) (lf 1008895936393117712) (lf 8560172049193664806954) (lf 10537361555)) (node (lf 66524279136281) (lf 7600977371862391160848) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817037) (lf 9150666026733141884986) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 6936723444023752441864) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 6272640663966070390804) (lf 2483200005)) (node (lf 29139809902597) (lf 98966985670700) (lf 8117513256112264724548) (lf 29139809902597)) (node (lf 1728707) (lf 85764860084252) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1004406080929234964) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555354756) (lf 3178813) (lf 9003001981259928535060) (lf 918820095555354756)) (node (lf 1433647) (lf 963877534855512118) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 837768490630152232) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 1004413779524010034) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925125) (lf 3375481) (lf 8560054953404329705510) (lf 12147925125)) (node (lf 101716973740197) (lf 1135043458626453624) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482309) (lf 1008923970718318636) (lf 16443482309) (lf 16443482309)) (node (lf 16980549813) (lf 1004423677276291154) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164982626875818004) (lf 878300893584719896) (lf 846774593728774194) (lf 10478164982626875818004)) (node (lf 1531963) (lf 8855446040869469945872) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 9298167931624653324364) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419804) (lf 9002776794681489833992) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 9002776801278559600660) (lf 4765048839)) (node (lf 56628003282983) (lf 131952334995500) (lf 1098989367538319434) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 1080949679992438812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927463) (lf 765702102982148132) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3260753) (lf 7453250307880231714852) (lf 13892706443)) (node (lf 131403384971407) (lf 1008908582051905594) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510207053) (lf 981896874993221672) (lf 6510207053) (lf 6510207053)) (node (lf 7584211053) (lf 101162318291000) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 9002857875967457067046) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 79167790317584) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 7600977391653600460852) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1099005867393450088) (lf 16577650871) (lf 16577650871))) (node (node (lf 270363) (lf 107212853018652) (lf 846777892263657528) (lf 270363)) (node (lf 138001260109979) (lf 819738698689347608) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 9002839845076273135624) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1677860873) (lf 3375401) (lf 8560117993903508357140) (lf 1677860873)) (node (lf 57728185999399) (lf 927837191689322542) (lf 57728185999399) (lf 57728185999399)) (node (lf 50032947060747) (lf 8855355975473992138780) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642281) (lf 122606553235492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570453523) (lf 3195229) (lf 7305739405685070168100) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 1080976073842098252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794641) (lf 1135030259721961512) (lf 794641) (lf 794641)) (node (lf 16846332147) (lf 909834883244310596) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094446217) (lf 107212047712272) (lf 7231952432688632627242) (lf 101715094446217)) (node (lf 101717107859607) (lf 1080943082922672144) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8855446060660679245876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 6125057697579801018376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269903) (lf 1008913529384468508) (lf 990893080339775544) (lf 1269903)) (node (lf 68723570810909) (lf 7527055291976643887128) (lf 68723570810909) (lf 68723570810909)) (node (lf 827459) (lf 122609103093823) (lf 827459) (lf 827459)) (node (lf 2056439) (lf 7748524298456525225992) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 90117) (lf 1958111) (lf 7748542312855034740744) (lf 90117)) (node (lf 2214830105) (lf 1134996726765027356) (lf 7305793462074738245692) (lf 2214830105)) (node (lf 16980091067) (lf 8264952076524132401176) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 1004392885984198664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 684626317392527492) (lf 3309867) (lf 7453331363877431509012) (lf 684626317392527492)) (node (lf 57728185999369) (lf 1008913530592428078) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 8855364982673246896156) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 1004403883113906214) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013723795) (lf 3375457) (lf 828752498637864996) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 981897981551394894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 837768490630152236) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1004423676336767044) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458905) (lf 810737552788455440) (lf 828755797172748330) (lf 12416458905)) (node (lf 828762948696850582) (lf 6715425569931664982032) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139035) (lf 9298276004821570879540) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114361) (lf 7231862342004387381256) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597575) (lf 17248952545) (lf 6567779561946705330196) (lf 1597575)) (node (lf 319523) (lf 119859854393384) (lf 9003002003250161090620) (lf 319523)) (node (lf 2105529) (lf 8855364980474223640600) (lf 2105529) (lf 2105529)) (node (lf 1876069) (lf 1044957718224109576) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3359031) (lf 8560181044298291658772) (lf 11476885643)) (node (lf 1053944579064422562) (lf 981891933230809140) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 113254932512808) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 1004410480452206634) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657363) (lf 3375473) (lf 909817291930681380) (lf 86321931657363)) (node (lf 33538930286629) (lf 1117012567442522202) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728661) (lf 1008908577555300396) (lf 1728661) (lf 1728661)) (node (lf 139104933028083) (lf 1098987168514957382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698111123) (lf 1134996725959720976) (lf 8560280135584721895466) (lf 14698111123)) (node (lf 11511308765289750364200) (lf 9298077826646756917264) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 9150512914241415659596) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 747672312182259720) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 9002758786880050085908) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 107214866432044) (lf 1044942872938086468) (lf 88255274414891845003001860)) (node (lf 13758931077) (lf 981870486713860124) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 1004418175557320724) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3260741) (lf 6567788577942053109796) (lf 1171471)) (node (lf 11142112669538808283150) (lf 1080963977066709046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 43435743043599) (lf 1116991671687872552) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 122607492759602) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838675991) (lf 3539321) (lf 6936804525309719674918) (lf 5838675991)) (node (lf 134702859460787) (lf 8264825971336519286800) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 1080987063388209196) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1098993765584724050) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361557) (lf 918823944382414872) (lf 882803390747803698) (lf 10537361557)) (node (lf 94902964506261946789871642) (lf 9298275985030361579536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305037) (lf 8265105228598277226574) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792886373586534460) (lf 8560090965708674318344) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 7453286327881157722132) (lf 11208351879)) (node (lf 127005875364007) (lf 138549404860460) (lf 1098999263142969436) (lf 127005875364007)) (node (lf 4765294601) (lf 8043591149838238384156) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 882795693293994020) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3277139) (lf 9002776810074652622884) (lf 1187857)) (node (lf 16174669969) (lf 1135009371618508858) (lf 16174669969) (lf 16174669969)) (node (lf 647185) (lf 981897974504865832) (lf 647185) (lf 647185)) (node (lf 17248952553) (lf 1004411581171810364) (lf 17248952553) (lf 17248952553))) (node (node (lf 31337759285257) (lf 107212852977692) (lf 9002902911963730853926) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 1008885487810969616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 9298077846437966217268) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515496) (lf 6272559592575707807752) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 778267) (lf 810737553593761820) (lf 8560172056890246201400) (lf 778267)) (node (lf 1126003273486385306) (lf 1116976278524985368) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843423) (lf 8855446081551400173658) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 8117414143935113560072) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 155659) (lf 8658067569) (lf 8117513223126915891208) (lf 155659)) (node (lf 6509830169) (lf 95668450738216) (lf 9002893916859104002108) (lf 6509830169)) (node (lf 12685058205) (lf 9150404799263056248856) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 846751500964691976) (lf 1876163) (lf 1876163))) (node (node (lf 83572548509830) (lf 3457325) (lf 846758101054357524) (lf 83572548509830)) (node (lf 1400875) (lf 1135002774548742190) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 9150566931048665137180) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549880550) (lf 1004411579695415334) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161436819) (lf 3514795) (lf 7748479277853414228004) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 1117005970372755534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512451469747699730) (lf 981883680853491756) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 122608700719172) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 837759150552727568) (lf 8560136020396645777450) (lf 1946378251)) (node (lf 1107986125593821334) (lf 8264952072126085890064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407790235) (lf 8265123229802647207990) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 8117306057544056471560) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7305649324896429572116) (lf 1335443)) (node (lf 1368227) (lf 131954482479144) (lf 7453376426261984362564) (lf 1368227)) (node (lf 565315) (lf 9298140881439586730008) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1099000913752653832) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758505099) (lf 3522871) (lf 909808495837659156) (lf 13758505099)) (node (lf 33538124898341) (lf 1080971125033140276) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315497029) (lf 131948911886376) (lf 7315497029) (lf 7315497029)) (node (lf 62129722466349) (lf 1044928579018416170) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147925139) (lf 3482023) (lf 990882085223497764) (lf 12147925139)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 1008918473160097836) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 1044946171204460618) (lf 16443662517) (lf 16443662517))) (node (node (lf 8043618171440365453450) (lf 89620398538776) (lf 8117396152626348228658) (lf 8043618171440365453450)) (node (lf 12416639129) (lf 8855364976076177129488) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 8855401037858544992332) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3424537) (lf 7231889370199221420052) (lf 1613957)) (node (lf 125356406513826) (lf 113262784528428) (lf 8560235114981610897478) (lf 125356406513826)) (node (lf 6912925767) (lf 1134992876326158364) (lf 6912925767) (lf 6912925767)) (node (lf 7986815079) (lf 1044916484390510612) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301723143) (lf 3195211) (lf 8117315080136474017828) (lf 5301723143)) (node (lf 11745452199) (lf 918836589504331834) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 1116992771199516712) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 3391869) (lf 8117396146029278461990) (lf 12282175639)) (node (lf 103916265447573) (lf 702640709391581200) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 1135039055815114796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 120953527591004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813397) (lf 963877532842246168) (lf 9002920932959310135346) (lf 10805813397)) (node (lf 103916399648923) (lf 8043483061248158040088) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890863261) (lf 8855446074954330406990) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224719069) (lf 7231952413996934955016) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 1035923583015338118) (lf 878300895061114926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860229) (lf 7527091322972686172188) (lf 860229) (lf 860229)) (node (lf 1908841) (lf 1004413778584485924) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3424599) (lf 7305712384087305895972) (lf 10805715081)) (node (lf 32439284441139) (lf 927853686511222860) (lf 32439284441139) (lf 32439284441139)) (node (lf 794701) (lf 1008923970718318632) (lf 794701) (lf 794701)) (node (lf 8255348851) (lf 1004423675799896124) (lf 8255348851) (lf 8255348851))) (node (node (lf 84122774184073) (lf 113262784528419) (lf 1044926380263669798) (lf 84122774184073)) (node (lf 30239992635415) (lf 810727101253910544) (lf 30239992635415) (lf 30239992635415)) (node (lf 2039961) (lf 8855364995867386429492) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259417144) (lf 7231790284410349322248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 516111) (lf 837759151358033948) (lf 8560181064089500958776) (lf 516111)) (node (lf 33539064504349) (lf 918817891967926296) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 7305793433487435923464) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 8560280116893024223240) (lf 1106053)) (node (lf 1319069) (lf 100066497314856) (lf 909830486070214716) (lf 1319069)) (node (lf 516155) (lf 9150422813661565763608) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 891787499385962504) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3457327) (lf 7748515297854340235284) (lf 5033287691)) (node (lf 32438613270539) (lf 837768497676632116) (lf 32438613270539) (lf 32438613270539)) (node (lf 8043708269824413548682) (lf 9298167905236374257692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 1044957720237375526) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3260771) (lf 9002857874867945439268) (lf 29139004497941)) (node (lf 31339638579221) (lf 1008923977362178134) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 1135006070465789996) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 945864779774967878) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959644171) (lf 927848735286345744) (lf 7453367404769078444074) (lf 3959644171)) (node (lf 66524279136309) (lf 8264961079325340647440) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 8265060181606887161914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 29140078370853) (lf 138551552344104) (lf 9002902928456405270596) (lf 29140078370853)) (node (lf 1614019) (lf 9150666008041444212760) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004400583371014164) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758603409) (lf 3440955) (lf 945837292856688660) (lf 13758603409)) (node (lf 1351112876580225060) (lf 918841538581725238) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 14832738507) (lf 1008901980485435432) (lf 14832738507) (lf 14832738507)) (node (lf 110016824881924623630630956) (lf 882803389875388466) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12147957909) (lf 3309941) (lf 1098968476817391652) (lf 12147957909)) (node (lf 64325524299797) (lf 1117024662070427760) (lf 64325524299797) (lf 64325524299797)) (node (lf 2007237) (lf 1008919572671741996) (lf 2007237) (lf 2007237)) (node (lf 136905641205941) (lf 1098989367538212938) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51129505521685) (lf 783715955561054232) (lf 7231970451485188653106) (lf 51129505521685)) (node (lf 16711622837) (lf 8265105194513416765456) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 9298140910026889052236) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 8117333079141820743688) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 8117333085738890510356) (lf 1006706695)) (node (lf 1368103) (lf 119859854393388) (lf 1098987168515063878) (lf 1368103)) (node (lf 127007486173319) (lf 963856087935975452) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449927719) (lf 1098959680724262932) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3342667) (lf 6789167521225479897124) (lf 11745239183)) (node (lf 16040452263) (lf 963872585778118714) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 1008908577555300392) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 990893079467360312) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159239) (lf 3506557) (lf 8117414160427787976742) (lf 12282159239)) (node (lf 134702591025301) (lf 8264843985735028801552) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650887) (lf 8855355985369596788782) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 127550597431391) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345237) (lf 1116999920173121560) (lf 9003056040948131495986) (lf 14832345237)) (node (lf 138001394393243) (lf 9297861658262689251352) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353181) (lf 9298239990318203011150) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975676) (lf 8117396129536604045320) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 22541666164741) (lf 3162407) (lf 7453313349478921994260) (lf 22541666164741)) (node (lf 22542605918217) (lf 878304193596047406) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7896125283639350624284) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1004423674189283364) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3440987) (lf 9002812838871671652388) (lf 1812111379)) (node (lf 63225878454323) (lf 1008918477656555596) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510190609) (lf 1135026961187029032) (lf 6510190609) (lf 6510190609)) (node (lf 8255332403) (lf 1099000917242314812) (lf 8255332403) (lf 8255332403))) (node (node (lf 12416393367) (lf 734172510832263184) (lf 801734199408476202) (lf 12416393367)) (node (lf 101717107957927) (lf 963849490866208784) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 8265123228703135580212) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 8559955857719852957704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319055) (lf 963877533110681628) (lf 9002920936257845018680) (lf 1319055)) (node (lf 68723570860061) (lf 1080947480969183256) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 882780301003620360) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 2105597) (lf 9003056017858387312648) (lf 1597573)) (node (lf 1319057) (lf 113260637044776) (lf 945859283089244220) (lf 1319057)) (node (lf 17248526521) (lf 8855355973274968883224) (lf 17248526521) (lf 17248526521)) (node (lf 1925283) (lf 1004418174752014344) (lf 1925283) (lf 1925283))) (node (node (lf 1400971) (lf 3227955) (lf 9002893894868871446548) (lf 1400971)) (node (lf 90068884532267570048622626) (lf 927848737702264884) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1679437) (lf 98959536521256) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 828755796300333098) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931263069331474) (lf 3244397) (lf 882795694166409252) (lf 10182836931263069331474)) (node (lf 64325524299827) (lf 1135024766928781398) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 1080963973643681836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681396) (lf 1044943972181205062) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537361547) (lf 1008913528579162128) (lf 882798992701292586) (lf 10537361547)) (node (lf 31339638497305) (lf 8043699229632225706000) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725987057755) (lf 7896134317226884448332) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 7231871349203642138632) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 6567788569145960087572) (lf 4630683653)) (node (lf 55528894308389) (lf 107214463729708) (lf 8560235113882099269700) (lf 55528894308389)) (node (lf 1613893) (lf 810733698323644444) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 882786897200971796) (lf 15638241477) (lf 15638241477))) (node (node (lf 112159850840196) (lf 3350935) (lf 1044916484659019796) (lf 112159850840196)) (node (lf 25841409253391) (lf 981884785264377910) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214727) (lf 918833285130780712) (lf 5302214727) (lf 5302214727)) (node (lf 110016824881924623227781164) (lf 1004418177570586674) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 765703203366191142) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 684626311150501904) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 1080981565829988396) (lf 14832672917) (lf 14832672917)) (node (lf 16443547829) (lf 1044950569250971730) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280084) (lf 819744752580083736) (lf 9002857882564526833714) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 9150593946049359642640) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 9150666036628746534988) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 6789203534629336137736) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 6789203541226405904404) (lf 9597689991)) (node (lf 30239321546759) (lf 131954482479148) (lf 1044950569519480914) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 1116978477548273692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1004396186398179364) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 3293521) (lf 7748398213060121411620) (lf 11745222791)) (node (lf 131403384938639) (lf 1008913531397734458) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583948877) (lf 1008918473160097832) (lf 7583948877) (lf 7583948877)) (node (lf 7584194665) (lf 122607895412792) (lf 7584194665) (lf 7584194665))) (node (node (lf 1253401) (lf 3408255) (lf 7453367402570055188518) (lf 1253401)) (node (lf 6936804533563976614036) (lf 810727101253877776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 8043699249423435006004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 134148204101727) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 89620667007004) (lf 9002857885863061717048) (lf 270351)) (node (lf 138001260044443) (lf 918817891967893528) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 9150566962934502342742) (lf 794719) (lf 794719)) (node (lf 1153060609204125884) (lf 7231970428395444469768) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2751602697) (lf 3457321) (lf 828743702544842772) (lf 2751602697)) (node (lf 57727112241161) (lf 963865988708352046) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979607051) (lf 9150503880653881835548) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584161833) (lf 1098968476817285156) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 3244381) (lf 7453313358275015016484) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 1117004870861127756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925713) (lf 1117024657037197352) (lf 925713) (lf 925713)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876937) (lf 89619861700624) (lf 7305739408983605051434) (lf 10268876937)) (node (lf 135802102669479) (lf 1116971880478507024) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 9150593965840568942644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 6272631650169745866760) (lf 17249018101) (lf 17249018101))) (node (node (lf 1826971) (lf 1080953531236483100) (lf 9003002001051137835064) (lf 1826971)) (node (lf 68723570745373) (lf 8264925054926368129048) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 127558314950719) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8117459179931387346952) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 1153058960071049438) (lf 8117477194329896861704) (lf 155653)) (node (lf 2214830097) (lf 1135014318951071772) (lf 8117450201319434911804) (lf 2214830097)) (node (lf 103916399665309) (lf 9297969744653746339864) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892581) (lf 1004393985495842824) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3326251) (lf 7748479269057321205780) (lf 684626317392527492)) (node (lf 10920940896786378440740) (lf 1080959579020197934) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129206509478091) (lf 8265105201110486532124) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465828) (lf 1004406082137194534) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161207443) (lf 3408225) (lf 9002839860469435924516) (lf 14161207443)) (node (lf 8929061901273753084066) (lf 1008919577168183374) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 918833285130780716) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416393353) (lf 878300893047848976) (lf 9002839863767970807850) (lf 12416393353)) (node (lf 1107986675685277862) (lf 7527082309176361648144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407855819) (lf 8855355989767643299894) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 7305649318299359805448) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1204363) (lf 2105585) (lf 6789140490831622602772) (lf 1204363)) (node (lf 352291) (lf 123156241842216) (lf 1044938474891575356) (lf 352291)) (node (lf 2105505) (lf 9298086838244058185752) (lf 2105505) (lf 2105505)) (node (lf 7315726437) (lf 74774039224328) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3424567) (lf 9002902902068126203924) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1008905283517022260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 117653515894824) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 1004413778987139114) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190675) (lf 3408241) (lf 9002920925262728740900) (lf 99516071190675)) (node (lf 33538930286613) (lf 1135026965952036954) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482323) (lf 1080966172666970156) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 1099000917913403462) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627467) (lf 1135014318145765392) (lf 990885383758381098) (lf 12550627467)) (node (lf 12416639157) (lf 7896134284241535614992) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 9298086866831360507980) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 9002758780282980319240) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 6567806583544469602324) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 112161125400620) (lf 9003056050843736145988) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 1008892084880736284) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867796758692) (lf 990873288056496148) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 3154255887) (lf 3293509) (lf 6789149506826970382372) (lf 3154255887)) (node (lf 11142328850567594852390) (lf 1080971125167358006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 1135006070465789992) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1099000916571226162) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 3187075) (lf 7231952430489609371686) (lf 5838921751)) (node (lf 134702322573477) (lf 8855121781696298680336) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 1117015860944044076) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684861595) (lf 918841536568459288) (lf 9002893911361545863218) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 702645107438092312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 8855401038958056620110) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 801715507710803976) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8117369114535909539860) (lf 13355835527)) (node (lf 127005875298439) (lf 138546787147820) (lf 1099005860212736104) (lf 127005875298439)) (node (lf 860231) (lf 8264952078723155656732) (lf 860231) (lf 860231)) (node (lf 16577781959) (lf 1004410480049553444) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224996691971784712) (lf 3293523) (lf 6789203550022498926628) (lf 1224996691971784712)) (node (lf 1974417) (lf 1135014320964337722) (lf 1974417) (lf 1974417)) (node (lf 7584096335) (lf 1008919572671741992) (lf 7584096335) (lf 7584096335)) (node (lf 140753663541480) (lf 1004413780195098684) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 84626873552489231146975240) (lf 10939293740) (lf 7748542329347709157414) (lf 84626873552489231146975240)) (node (lf 9002857885867424645268) (lf 1080943082922639376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711868569) (lf 7896134304032744914996) (lf 16711868569) (lf 16711868569)) (node (lf 113643749955258445950943288) (lf 6567707497755597504520) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 188431) (lf 878300893853155356) (lf 882806689282687032) (lf 188431)) (node (lf 1126002723126591642) (lf 1134990677302902808) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827035) (lf 9150593986731289870426) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 8560136001704948105224) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 548875) (lf 8658067553) (lf 8560235080896750436360) (lf 548875)) (node (lf 6509830161) (lf 107214061027368) (lf 8560181066288524214332) (lf 6509830161)) (node (lf 16980091061) (lf 9297978751853001097240) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 846751503112175624) (lf 1876131) (lf 1876131))) (node (node (lf 83572548509828) (lf 3506477) (lf 9002857866071852417044) (lf 83572548509828)) (node (lf 32438747504683) (lf 1135014320159031342) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 9298140883638609985564) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880548) (lf 1004418176765280294) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 8117414159328276348964) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1135020368882270286) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 1008905279020367916) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 1098986069003329604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3959660571) (lf 918823943845543952) (lf 846770195682263082) (lf 3959660571)) (node (lf 1515577) (lf 8855247882485865283600) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 8855446061760190873654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3260675) (lf 7453223277486374420500) (lf 1597587)) (node (lf 1400995) (lf 136350381572136) (lf 7748524331441874059332) (lf 1400995)) (node (lf 581699) (lf 8855446045267516456984) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1004392886789505044) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603403) (lf 3277113) (lf 9002920916466635718676) (lf 13758603403)) (node (lf 59926403964965) (lf 1135006073083625524) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315628109) (lf 136347495268392) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429645) (lf 1044957720505810986) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339658901) (lf 3178869) (lf 9003001990056021557284) (lf 99516339658901)) (node (lf 64325255864341) (lf 1117015865977405536) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810629) (lf 1080976068271767596) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 1044957722653294666) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286173) (lf 107212584583192) (lf 8560118010396182773810) (lf 1286173)) (node (lf 16711622839) (lf 9150512881256066826256) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861196) (lf 9298122895628379537484) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727732019261) (lf 7305676339897124077576) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 7305676346494193844244) (lf 11074183301)) (node (lf 125355399856260) (lf 117658683621420) (lf 990900776921169990) (lf 125355399856260)) (node (lf 5839052807) (lf 810733698323677212) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1044957719029415956) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301985295) (lf 3244363) (lf 8560036937906308562980) (lf 5301985295)) (node (lf 11745452175) (lf 918841538850160698) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 1135007169977434152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 1004413779926663224) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429659287) (lf 3416479) (lf 8560118003799113007142) (lf 14429659287)) (node (lf 134702859493557) (lf 702640709660016656) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248573974) (lf 1135043453861691436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 122610311331932) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684894365) (lf 981891931351760920) (lf 8560235103986494619698) (lf 12684894365)) (node (lf 138001394393267) (lf 8264843990133075312664) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 9150593980134220103758) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 7305739390291907379208) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 6936804515414115024916) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 819750800632234030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565257) (lf 8264961085922410414108) (lf 565257) (lf 565257)) (node (lf 66528037642343) (lf 945846088077295652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187977) (lf 3490135) (lf 8117369123332002562084) (lf 1187977)) (node (lf 30240126951443) (lf 963882483530252364) (lf 30240126951443) (lf 30240126951443)) (node (lf 925773) (lf 1008926169741606952) (lf 925773) (lf 925773)) (node (lf 7852679251) (lf 1044957721713770556) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893333) (lf 138551552344099) (lf 9003056034351061729318) (lf 10268893333)) (node (lf 65424633258023) (lf 819734300642869264) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950489) (lf 9150512901047276126260) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710125199416) (lf 7305577260705321746440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86441664369572614215221262) (lf 878304192388087836) (lf 891813888537444408) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 927825091356885016) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 9150666047623862812768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 7453367386077380771848) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 990866692060708872) (lf 1138821)) (node (lf 15100813469) (lf 107214597963816) (lf 9002920938456868274236) (lf 15100813469)) (node (lf 516151) (lf 7600977376260437671960) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1004411577682149384) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3506479) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 58827831877675) (lf 878304193998700596) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 9150666010240467468316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 122606687453222) (lf 7449960523) (lf 7449960523))) (node (node (lf 29138736029701) (lf 3309923) (lf 7305793448880598712356) (lf 29138736029701)) (node (lf 64325255864371) (lf 1080981571400237142) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309248211) (lf 927841584031383596) (lf 16309248211) (lf 16309248211)) (node (lf 66528306044981) (lf 1004418178912763974) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6107127819) (lf 963877532305375248) (lf 7748515309948968140842) (lf 6107127819)) (node (lf 31339772715033) (lf 8855256889685120040976) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 8855355991966666555450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 6567788562548890320904) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 738671709997269012) (lf 2483101701)) (node (lf 24741763391493) (lf 95668450738220) (lf 8560199085085080240196) (lf 24741763391493)) (node (lf 1630403) (lf 9298239960631389061144) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004403881905946644) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603397) (lf 3506491) (lf 8560280123490093989908) (lf 13758603397)) (node (lf 1351139265865949226) (lf 927841589735833654) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14832738501) (lf 1080959575597105192) (lf 14832738501) (lf 14832738501)) (node (lf 110016382146554406048989228) (lf 1004410480989077554) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537312389) (lf 3342709) (lf 6789167522324991524902) (lf 10537312389)) (node (lf 64324987297813) (lf 1135039058432458864) (lf 64324987297813) (lf 64324987297813)) (node (lf 1613973) (lf 1080977167783411756) (lf 1613973) (lf 1613973)) (node (lf 16712114357) (lf 1099000918181838922) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569877) (lf 878297595049787416) (lf 8117414167024857743410) (lf 51131384569877)) (node (lf 16711622809) (lf 8265123208911926280208) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977997) (lf 8855446073854818779212) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329235005) (lf 8560054936911655288840) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 8560054943508725055508) (lf 2617319431)) (node (lf 30239724216359) (lf 123156241842220) (lf 8560280153176907939914) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 981870486713892892) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986798663) (lf 1099000914557960212) (lf 7986798663) (lf 7986798663))) (node (node (lf 13892722831) (lf 3178833) (lf 6936741473815424745508) (lf 13892722831)) (node (lf 96218744414351) (lf 963877535123947578) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 1080966172666970152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1044936275599810616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 3539325) (lf 8560136018197622521894) (lf 14429642887)) (node (lf 103915996881045) (lf 8855139796094808195088) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 8265105211006091182126) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 127558314983528) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832607389) (lf 1135014318682636312) (lf 1098976173398786098) (lf 14832607389)) (node (lf 102816351084699) (lf 83565836828696) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 9298276019115222040654) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872513900345000124) (lf 8560117987306438590472) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2751537157) (lf 3260711) (lf 7748461254658811691028) (lf 2751537157)) (node (lf 57727112241189) (lf 918829992434565166) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 8043699236229295472668) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032805) (lf 1044957720103157796) (lf 8121032805) (lf 8121032805))) (node (node (lf 3422724115) (lf 3490139) (lf 6936804524210208047140) (lf 3422724115)) (node (lf 32439284424723) (lf 1008918479804039244) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932433) (lf 1080987063388209192) (lf 7583932433) (lf 7583932433)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520954912905) (lf 878287698908119056) (lf 9002812842170206535722) (lf 88520954912905)) (node (lf 101717107957911) (lf 981863889644126224) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 9150566944242804670516) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130793) (lf 666607518889443336) (lf 16712130793) (lf 16712130793))) (node (node (lf 1826977) (lf 981891931620196380) (lf 945857084065988664) (lf 1826977)) (node (lf 33538661785629) (lf 1116976278525018136) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 122606687084582) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 9002893888271801679880) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 1098953083654602760) (lf 1138823)) (node (lf 15100813457) (lf 113262784528424) (lf 9002956967253887303740) (lf 15100813457)) (node (lf 1548449) (lf 9150503878454858579992) (lf 1548449) (lf 1548449)) (node (lf 1990851) (lf 990866691188293640) (lf 1990851) (lf 1990851))) (node (node (lf 1663115) (lf 3277107) (lf 7453376399873705295892) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 963869287243235380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 100059182366760) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 1004403883382341674) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182836929063844724740) (lf 3260781) (lf 9002893903664964468772) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 1008926174237950042) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 1116992771199516716) (lf 1810643) (lf 1810643)) (node (lf 13724918087124272316468) (lf 1044957722384859206) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12550643867) (lf 1080953530431176720) (lf 8117459198623085019178) (lf 12550643867)) (node (lf 66524279119913) (lf 8265060158517142978576) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555816989) (lf 8043708269816829296716) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 7748380183268449107976) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 6789149498030877360148) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 100066497314860) (lf 945863681135755332) (lf 88253503491431971867082756)) (node (lf 6778626117) (lf 819740897712603164) (lf 6778626117) (lf 6778626117)) (node (lf 15638241445) (lf 1004410478975811604) (lf 15638241445) (lf 15638241445))) (node (node (lf 112160656195722) (lf 3547567) (lf 9003056024455457079316) (lf 112160656195722)) (node (lf 61026049810471) (lf 981891933365026870) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302214671) (lf 927840484519739432) (lf 5302214671) (lf 5302214671)) (node (lf 1957999) (lf 990889780932476978) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3449251) (lf 6789203551122010554406) (lf 1237015)) (node (lf 134702591025331) (lf 6641512492847125954576) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482261) (lf 1008926169741606956) (lf 16443482261) (lf 16443482261)) (node (lf 9298276040563618513076) (lf 1044957723190165586) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020239958042) (lf 878301993096364056) (lf 7305793456577180106802) (lf 10478164998020239958042)) (node (lf 67624059232299) (lf 9298167898639304491024) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 9298239989218691383372) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 6936777487219280986120) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 6936777493816350752788) (lf 10134560903)) (node (lf 56628540153895) (lf 136350381572140) (lf 1098993765584830546) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 1134992876326191132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1004400584444756004) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3162451) (lf 8117333094534983532580) (lf 13892706439)) (node (lf 1071952929991475342) (lf 1080966176089964602) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302231057) (lf 1080976068271767592) (lf 5302231057) (lf 5302231057)) (node (lf 8657969261) (lf 1099000916973879352) (lf 8657969261) (lf 8657969261))) (node (node (lf 13745439023113) (lf 3441023) (lf 8560172046994641551398) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 918813493921382416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843415) (lf 8265060178308352278580) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 134155384815724) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 107212853051420) (lf 7305793459875714990136) (lf 778273)) (node (lf 846779546229620890) (lf 981868287690604568) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7305757404690416893960) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2751668233) (lf 3522857) (lf 9002839851673342902292) (lf 2751668233)) (node (lf 31338833158153) (lf 981880387217866798) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385855918146) (lf 9298077833243826683932) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121032745) (lf 1099000915631702052) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403094675) (lf 3277149) (lf 7748461263454904713252) (lf 10403094675)) (node (lf 102816619602099) (lf 1135019264605519907) (lf 102816619602099) (lf 102816619602099)) (node (lf 7584096273) (lf 1135039055815114792) (lf 7584096273) (lf 7584096273)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393365) (lf 107212047745040) (lf 7453313361573549899818) (lf 12416393365)) (node (lf 100617327796375) (lf 1134986279256424464) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 9298167918430513791028) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 6567779555349635563528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237135) (lf 1080971123422527516) (lf 1044936275868319800) (lf 1237135)) (node (lf 95509714816837451367415836) (lf 6715425574329711493144) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942183) (lf 666607518017028104) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 8560181037701221892104) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 548869) (lf 2105473) (lf 909801898767892488) (lf 548869)) (node (lf 6509830173) (lf 10939105320) (lf 8560172059089269456956) (lf 6509830173)) (node (lf 139100906021045) (lf 7527091320773662916632) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925349) (lf 1004400582565707784) (lf 1925349) (lf 1925349))) (node (node (lf 79174032212100) (lf 3375405) (lf 8117414150532183326740) (lf 79174032212100)) (node (lf 10920940896786378440712) (lf 1116988376039227438) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813212455051) (lf 8265123215508996046876) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033582820) (lf 882796792805621798) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013756563) (lf 3440993) (lf 7231970443788607258660) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 1008919579315667022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668972421186) (lf 927840484519739436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 1044957722250641476) (lf 16309182643) (lf 16309182643))) (node (node (lf 6789122479188201341064) (lf 819744752043212816) (lf 7231970447087142141994) (lf 6789122479188201341064)) (node (lf 1107986675685277846) (lf 7600869285471334072336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 120410684874907) (lf 8265069186607118663734) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 7453223270889304653832) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 2105569) (lf 6936714443421567451156) (lf 1335435)) (node (lf 417827) (lf 123158389325864) (lf 9003056046445689634876) (lf 417827)) (node (lf 140750106329248) (lf 9298122867041077215256) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852597349) (lf 122604674187272) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3473719) (lf 8117477200926966628372) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1008913530995081268) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625469003) (lf 119852807585832) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 1004418177033715754) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876947) (lf 3441009) (lf 945846088949710884) (lf 10268876947)) (node (lf 64325524332597) (lf 1080987063388209187) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400389) (lf 927853678659469356) (lf 16443400389) (lf 16443400389)) (node (lf 136905641320629) (lf 1004418179181199434) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14698111115) (lf 734172511369134104) (lf 1044928579286925354) (lf 14698111115)) (node (lf 101717107974297) (lf 8043708236831480463376) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555702301) (lf 8043744298613848326220) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 6789167505832317108232) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1220741) (lf 3375385) (lf 6789167512429386874900) (lf 1220741)) (node (lf 125906229436549) (lf 112163272884268) (lf 1098986069003436100) (lf 125906229436549)) (node (lf 1630279) (lf 1080949679992406044) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 990873288258060308) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3342661) (lf 6936723459416915230756) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 1135007172595253302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 1008906378532012072) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 1004406083345154104) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893331) (lf 3219847) (lf 7305739406784581795878) (lf 10268893331)) (node (lf 134702322573461) (lf 9150269686876188377104) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1135030259721961516) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1044956066809110620) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345243) (lf 927848735823216664) (lf 8560181060790966075442) (lf 14832345243)) (node (lf 94905178124558541550600218) (lf 702645107706527768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 8265123242996786741326) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 9002812823478508863496) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8560090972305744085012) (lf 11208417415)) (node (lf 819750800901554310) (lf 138551552344108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581641) (lf 9150395794262824747036) (lf 581641) (lf 581641)) (node (lf 16577781927) (lf 891802892548751396) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187983) (lf 3342675) (lf 6936777502612443775012) (lf 1187983)) (node (lf 16107552912) (lf 927853678659469347) (lf 16107552912) (lf 16107552912)) (node (lf 6510206993) (lf 1080977167783411752) (lf 6510206993) (lf 6510206993)) (node (lf 1990771) (lf 1004418178241675324) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345598996) (lf 95668450910254) (lf 909818391442309158) (lf 10330428900450345598996)) (node (lf 1499191) (lf 1116971880478474256) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 8043708256622689763380) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515448) (lf 6789068426640514777096) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 516119) (lf 819744752848519196) (lf 9002893914660080746552) (lf 516119)) (node (lf 1548349) (lf 810731499300421656) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 846751503984590856) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 548883) (lf 8658034801) (lf 945830695786921992) (lf 548883)) (node (lf 10805813401) (lf 98966985670696) (lf 8117477222917199183932) (lf 10805813401)) (node (lf 16980091037) (lf 7527109335172172431384) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 882780300131205128) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3359023) (lf 7305793440084505690132) (lf 1138699)) (node (lf 25841543503883) (lf 819754099167117364) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410416439435) (lf 8855446047466539712540) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3162467) (lf 8560136017098110894116) (lf 1220629)) (node (lf 33538930286643) (lf 981902379597906006) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 1080962874132037676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159669) (lf 1099000917779185732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6107144219) (lf 918841536031588368) (lf 9002857878166480322602) (lf 6107144219)) (node (lf 31339772813353) (lf 9150395787665754980368) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 9298167919530025418806) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 738665112927502344) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7748371182666264117268) (lf 7158066364012550996100)) (node (lf 1466531) (lf 136352529055784) (lf 8560181070686570725444) (lf 1466531)) (node (lf 614467) (lf 9150593950447406153752) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537279621) (lf 3359035) (lf 8117513229723985657876) (lf 10537279621)) (node (lf 59927477723179) (lf 1135014320561684532) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 138546786959400) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 1004403883919212594) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537345173) (lf 3228021) (lf 1044925280752042020) (lf 10537345173)) (node (lf 33538661720085) (lf 1135030262339436640) (lf 33538661720085) (lf 33538661720085)) (node (lf 2007261) (lf 1117004865827602476) (lf 2007261) (lf 2007261)) (node (lf 16980582645) (lf 111057922941002) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025429) (lf 89620398571544) (lf 828760195219259442) (lf 33537051025429)) (node (lf 136901614297241) (lf 9298086833846011674640) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492372788972978204) (lf 8265123241897275113548) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 70926889558125) (lf 7453250292487068925960) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 7453250299084138692628) (lf 13221798021)) (node (lf 1026919682161262724) (lf 117660831105068) (lf 1044943972449714246) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 918820090991181852) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 81371108990996) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3260747) (lf 747687705345048612) (lf 9731956875)) (node (lf 16040452267) (lf 927843788759089210) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 927843783054671912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 945857083193573432) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 3441021) (lf 828753598149492774) (lf 12282159251)) (node (lf 101716973625493) (lf 7526974222785304559632) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 8264952088618760306734) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 1098999263142862940) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832378013) (lf 1008913529116033048) (lf 8560280139982768406578) (lf 14832378013)) (node (lf 103916399583387) (lf 8855139800492854706200) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 9298167932724164952142) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 7453313342881852227592) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1122313) (lf 3309861) (lf 7231952420594004721684) (lf 1122313)) (node (lf 8486322024707295297670) (lf 878301994572759086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 7527109337371195686940) (lf 7046995977) (lf 7046995977)) (node (lf 62129454243881) (lf 1004418176631062564) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1319057) (lf 3539287) (lf 8560090981101837107236) (lf 1319057)) (node (lf 63225610018867) (lf 981896882039767116) (lf 63225610018867) (lf 63225610018867)) (node (lf 630801) (lf 1080983764853276712) (lf 630801) (lf 630801)) (node (lf 7852679219) (lf 103361341546556) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094462601) (lf 734170311808974864) (lf 6789203553321033809962) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 918813493921415184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983000) (lf 9298086853637220974644) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905775554793) (lf 7453151213295266594824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319067) (lf 918841536836894748) (lf 8117477220718175928376) (lf 1319067)) (node (lf 33539064438813) (lf 981868287690637336) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 9298240000213807661152) (lf 17248821469) (lf 17248821469)) (node (lf 115457138689183988937637950) (lf 8117450172732132589576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 9003001974662858768392) (lf 1204357)) (node (lf 10805780625) (lf 102265520603176) (lf 8117513251714218213436) (lf 10805780625)) (node (lf 516143) (lf 8043699234030272217112) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1004413776705437704) (lf 1990891) (lf 1990891))) (node (node (lf 1171595) (lf 3522863) (lf 8560172037099036901396) (lf 1171595)) (node (lf 32438747488267) (lf 918833290969448500) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058123378647646346) (lf 9298239962830412316700) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891))) (node (node (lf 83417800140907063963435012) (lf 3342691) (lf 7453367401470543560740) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 1117010368419266646) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569875) (lf 963870381587218476) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 990900776048754758) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107389979) (lf 981891930814890000) (lf 8117450191423830261802) (lf 6107389979)) (node (lf 66524279136297) (lf 7527109330774125920272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 8265105217603160948794) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 6789149491433807593480) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 9002749779680795328532) (lf 4630585349)) (node (lf 55528357437477) (lf 107214061027372) (lf 909834884116725828) (lf 55528357437477)) (node (lf 1663171) (lf 9298275989428408090648) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 846758098034458644) (lf 6778560549) (lf 6778560549))) (node (node (lf 85771571773572) (lf 3522875) (lf 990873289130475540) (lf 85771571773572)) (node (lf 1351139265865949220) (lf 927848737836482614) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 120960038027460) (lf 819754091852234792) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623630434348) (lf 1004411580500721714) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12147990677) (lf 3252619) (lf 6936741474914936373286) (lf 12147990677)) (node (lf 103916265447603) (lf 1135039060579942512) (lf 103916265447603) (lf 103916265447603)) (node (lf 2007189) (lf 1135020364117164076) (lf 2007189) (lf 2007189)) (node (lf 16980549861) (lf 990907373118521426) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478020867438799962132) (lf 810737553325326360) (lf 8560136024794692288562) (lf 10478020867438799962132)) (node (lf 1116994424628740248) (lf 9298140877041540218896) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709890977949) (lf 9150593979034708475980) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 765686710691774472) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 765693307761541140) (lf 2617368583)) (node (lf 25841275035655) (lf 123158389325868) (lf 1044946171472969802) (lf 25841275035655)) (node (lf 963883583311200390) (lf 1008892084880769052) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6912794663) (lf 1004393987374891044) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3211601) (lf 7231889378995314442276) (lf 11745222795)) (node (lf 131403384971431) (lf 981891933633462330) (lf 131403384971431) (lf 131403384971431)) (node (lf 647245) (lf 927853678659469352) (lf 647245) (lf 647245)) (node (lf 1974385) (lf 1044957721445335096) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 3359103) (lf 846767996659007526) (lf 14429905047)) (node (lf 134702859460773) (lf 9297861653864642740240) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1099005860212703327) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939732) (lf 89620666974236) (lf 8560136028093227171896) (lf 8117414157133615939732)) (node (lf 138001260109995) (lf 810731499300388888) (lf 138001260109995) (lf 138001260109995)) (node (lf 9298167940976811278492) (lf 8265123247394833252438) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606779068) (lf 828737105475076104) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 8117396136133673811988) (lf 22541666230281)) (node (lf 31338833174537) (lf 918841538044854318) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 8265060165114212745244) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098345) (lf 90167202013220) (lf 8121098345) (lf 8121098345))) (node (node (lf 5570207763) (lf 3539291) (lf 7231952429390097743908) (lf 5570207763)) (node (lf 63225878470707) (lf 1080976071694614604) (lf 63225878470707) (lf 63225878470707)) (node (lf 925793) (lf 1117015860944044072) (lf 925793) (lf 925793)) (node (lf 16577896691) (lf 1004411581708681284) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805780629) (lf 89619861667856) (lf 6936804527508742930474) (lf 10805780629)) (node (lf 135802102669491) (lf 1008885487811002384) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033349713947) (lf 9298140896832749518900) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 9002677715489687502856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269911) (lf 1008895937198424092) (lf 8560280143281303289912) (lf 1269911)) (node (lf 68723570810925) (lf 1134990677302935576) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 122608834625599) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 6125057704176870785044) (lf 1204359)) (node (lf 1843361) (lf 117660831105064) (lf 8560280145480326545468) (lf 1843361)) (node (lf 2105533) (lf 9298077831044803428376) (lf 2105533) (lf 2105533)) (node (lf 1990819) (lf 1004423672310235144) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3309875) (lf 7748524305053594992660) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 963877534721294388) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241755211) (lf 102258474057768) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 1004406082405629994) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182836931262867980292) (lf 3342701) (lf 8560181053094384680996) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 1008926176385433690) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728709) (lf 1135007169977434156) (lf 1728709) (lf 1728709)) (node (lf 13724936101522781798452) (lf 108858899685446) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14698127515) (lf 1080971122617221136) (lf 8560181056392919564330) (lf 14698127515)) (node (lf 66524279119897) (lf 8855355968876922372112) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605901) (lf 8265069198701746569292) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 8117315064743311228936) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1122437) (lf 3178773) (lf 6936723450620822208532) (lf 1122437)) (node (lf 88255274414894044227608610) (lf 107214597963820) (lf 8560280149878373056580) (lf 88255274414894044227608610)) (node (lf 11953940561512599404548) (lf 837755296490520604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845))) (node (node (lf 112160656146564) (lf 3178821) (lf 1098959680724369428) (lf 112160656146564)) (node (lf 61026049810447) (lf 1008906383028650038) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449731143) (lf 1008905279020367912) (lf 7449731143) (lf 7449731143)) (node (lf 7584211023) (lf 1004423675128807474) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910035) (lf 3473785) (lf 6936777503711955402790) (lf 1677910035)) (node (lf 103915996995749) (lf 7526956208386795044880) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443285653) (lf 1080983764853276716) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 115455969452114) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 837759151089598488) (lf 8117450195821876772914) (lf 10478164998020038606868)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766861) (lf 9298276018015710412876) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672121417788) (lf 7231925392399170682888) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 7231925398996240449556) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 136352529055788) (lf 1044956067077619804) (lf 88859811084653856798556166)) (node (lf 581701) (lf 7527055294175667142684) (lf 581701) (lf 581701)) (node (lf 15638257831) (lf 1004403882979688484) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892968591) (lf 3195219) (lf 8560054952304818077732) (lf 13892968591)) (node (lf 1433745) (lf 1116994973108994106) (lf 1433745) (lf 1433745)) (node (lf 794703) (lf 1117004865827602472) (lf 794703) (lf 794703)) (node (lf 13577380161132323242088) (lf 882808887433527356) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 31337759301653) (lf 3506559) (lf 882796793678037030) (lf 31337759301653)) (node (lf 9002857885867424759956) (lf 927820693310341136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2040023) (lf 8855355988668131672116) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 6051198663690790535176) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 221207) (lf 783715955829489692) (lf 7453367412465659838520) (lf 221207)) (node (lf 1126003273486450858) (lf 1008889885857480728) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778327) (lf 8855446079352376918102) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 7453331357280361742344) (lf 1056887) (lf 1056887)))) (node (node (node (lf 84122371432583) (lf 3162411) (lf 7231970434992514236436) (lf 84122371432583)) (node (lf 57728185999397) (lf 981891932828155950) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 8043708243428550230044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 765703202493775910) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3293533) (lf 8117396144929766834212) (lf 12013707411)) (node (lf 100617462112403) (lf 1135019269370642508) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716473472877428752) (lf 1135043453861691432) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715631349897) (lf 783715955024183312) (lf 8117396148228301717546) (lf 101715631349897)) (node (lf 135801968418983) (lf 6641611572038928285712) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 9150666023434607001652) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 6789140484234552836104) (lf 16712114409) (lf 16712114409))) (node (node (lf 1826967) (lf 1116982328255512604) (lf 9003056044246666379320) (lf 1826967)) (node (lf 12685107381) (lf 7527082313574408159256) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 1004384089891045384) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 891787500258377736) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p38537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc2485277845e49da267c5e9099d13362f484cc89a717a4269426d845609b2134c22b04d109be115826e854f08b415342d5813e0b52181c22f06050c1e11783068a3710e428d42678456099a22dc43508b5156e2f3855a861708bc1854305845e0c12184c22f06110aa611682a888bb10d422e4459886a116222ac43508a9115e21a8456892b10dc24a4497886e125a93cc6cb24f116562f285948b2317942c8458f8bca163a2c9c5e50b2549ce21b92728be3178c2f840db886a036a9adc22d26b50d663208358849f08a412752ff845e4bfa35bc22b0d6d4e960b393a3920e212e49e884a83c3081407281e1036d218643081eca743184439e48ed921623b2452c93d11494e7e1728b8ea73b0b3404f82a4a737210c49953998cce197c3c542db900a0b6c10040db80d619a422e40d781b6035c01753978036182c12653958c26008c135531b89e24c6a9c9c79b0b821f529c8c60504994e3e0c681ba90bb22f442e538d842e061a9c5c79d07bd4e2632f8688a70f1b243638620a70b052c1c15383920e24ee49e893aa703197c342537f80be010404153458c864d129bec7f30ff21f429bdc04725694de60f781f7030d221645d8884a6ef07d40ff8186a6eb006c0118082a6e71fd43eb537180be09b29b7c6670cc6201217cc22705f14db61078186a6d71e741f053698d26089415792eaa60b205c98253679036109a9b2c04102f602229b1c4350cba11629b0c22b0cbe09a29afc21926bb1034213535b8d42029c153535990121c4c3de53578d261a5c91b53559b6236f42cd8db4906710bc34b883326a7089404a829e84a308a4128443f8c5e10fa462c9011189093e321804f049d4d46320873ca69f03dc01c833525964b0c08e48439202210a9a6c6e30dc22012124c0490491238e31a822111c62374490894510da24b4121934b87421c72128c04904a14d264638845917621129a3c63d0dc94d16027824ca687183c30887a8a683181c30487a8a4f719a493d533f8ff61fe4131838b03fa0b72268c5e301aa134299ec827043e109a99dc8270be14ca640d87d6924b252c4a6892486b308a41ac9328a5f318b401a92f8a67318b43d986b8a66f1e5c40a8804a66b10d42f485e708b94cce3bb878710094cc616e80a101be1252997c09505394a9e37780f50e3e4a9c17d4899928a2262996d32d0d521aac6dc532d9a561a9c6a3532b84520d3c994c04d049d4c9e993827d04ee4322993d14504e643da992d3250c6a18c49235325a23618b488e53238216146a1b7c41506dd4c861b9927aa63f0274249531d8bce4a0c017819904014c6e27e84e51731223e4ac888ea63306e498bc90510ab253442a41e58e8607923cbc7990f2e1882060c6990da902f605e8015018109ae115826aa62b027424a527b845649ea989c6390f021a12988c79b0b821f5a987c18f0af54a962f480df25494c3604e84969213242c484530b8c7a0b26024824c83cb105412a86c1059207941b853098f2a065c1e253078f4a4c163638804a60717943d38804a6031cbc3ea52ff8e0e042c18352eb8c064bac35c52fd864203d408f52fb8c56090a97cc22125ef0cc41588244a5eb1e7440252f3902e1f42978c91b10d54bbe4748959108d4bb61408240a5d724644a2890ea5d31ec438f52e78d221ad2972c03f01da02ea971c1ad023d4b86215843ea5bf1ecc2fa52dd816e070c0e58200a5b7230448dc93712354b6636b82e6a5af073407580b6a5ab183430382a4a5a71ecc38f482f905e24c438f52d18eb2055c1c348c98c1a182419f83c9061105d64648945117d05ae0ba816b04014b3e319803b087d4b3607b811ea59718d419a8244a593081c0f685ed10be256448152c788621bb407b850ca58b047c961c86d1083248442047798ede1de440252c18096111295fc1430e824af60b492bb8ed64ae6427890b12814ade20a81410e860dc43b588a312b224e2125c63d04954ad604d80b6811b08a41168f7a81170234009808aa5671dd4957c78510091aee21b92ae8d6f197c1bc806704d917d635d85f50d6d4ac634884a70d714abe35080a709294ab604d82cb05494aae09d8025255203bc05b52a981fa03ec10052a79132251449652a58da61342951c5e90da613523edc2af21b91f663ec87f10fb54a86034802ea4eb08bc1a39274a53f17a4268528b85960b9a43fd28b10fd4a764a288c8a53719049425299928a21fa94bc14d0401464e349869123254a5641788e2a527190c126489d905e2272948c229069e0922947c8cd126e2382441c63d049920ce23f883311054a36464928b928a2462944c63d0c86490a468c229049120ce41988d0849b08a41264873928a21ca415c91b105624bc38f52879136220649b8880a50b08a4128483b925620ea941c15102aa00ba940c153029e00ba93fc149028e00ba93ec79b033e164293dc06b04d949e62f2848309a107ae0f581e10f260f1c3df88af12b2252293bc33b01fe0c1a16ac22b05aa0a8293ac0ff0dfa0c1a939c19b033e125a937c7f70fea10d421b84d4a4db189c3b0871684830884120526ba4da49ac9379113062246ea936d26d064e0c3c19190f2a4e31fc40ce83e0a4df0c5419590e6a4d749ac936d26d06360cc4872526da20a0c5c8d8526ba1ea46a418f91daa4d313dc2708d9ea4cf13ac27784d71751) (ReplayFast.packedGroup 6 0x14443fc8590a7d310e421b858ea5fb06740eb41478292051c05a92fca7af1d1c1b7448b8916069c2c953d5803e04ea974c48325d14eee6b68168a7674f040db539f83460802974c7f10fea360e2c98d7f83f24a7a6bdc955037935d642d88b49adb212c42f4d11808e02da5c7c1f90b2517262e48d11171e35846bd8d6d01664ffa6b6c5c91a222e3c6b093bb1af5358610a941e971f35fc27d8b8f0b9213b49ea4d5180c24d92688cd111aa24e7a688c5c91a2235846bf84f10b8e35ea6a8cd111ac213cc6bd85c70b9134462e885c89987010402e802e98cf1a8494f48bb8cca116a2e4c5c90436330c6bd88270be217142e48c67198635ec1728d7f11764f5a661c2e509ee35fa45dcd1105ca35fc6c186a907f6330c413821b0be2165c2da8d75031e138433d88bb1ad917266338b8f040a50fc6bf85c91b064ba46338b8f0b92360ca1f8d7f104a08141708d11017a354466183fb018a4eec6bd85f10b6a01ec2cb8d7512b2063c9d945c989f235ec10f943f1afe209427c8d7b0be217249f48d60a5d307cc10f8d7b09ce13cc40685a91ada358497488f1120617b2a1fc4fd09ea35ec6b08951843e209c4a8543d843a4f0e40c93c2a87719041285403854a0a843509402a87317242f85437843e25429f5c21510464faaa1ac2150b96507a98ec0af263950ce0cc819b005d50c60a08168a85f08041be82dca85b1fcc1c4542b833204a40eb54298fe61fe43eb5393a72614ac0eb54278ea22012a12c7011009508e36282c6a8430134942540d87e650321e3c18d0f260f1aa0fc8230be14a5e2f39296a83b0a341e3541ba4f2120c06e80d90b1e145c0175419922a23ac2a653bf90324efaa0bc8190b924f1aa0ac871118d504e0fe8186a8234a041c4540f8f4e1652a06c18d0b52081c9e7540b90aa06f2a04c14b070d501e3048306a80b011c05c54038352164aa00c85510c1255642e8954a7ff13ac6b053fd8e521f422bdc1970af54fee0a58388a7f3197c9fa53f7890612da9fac05f04d54fce1569014a78b208c9e253f18d9a1b929f7c65f04d54fb60c2808aa7d7171c2f853e989de4e7a9f3c19f0b254f96334845aa7c71e442bd53e189064a920f5c7930f7e07ac4a4888f058d4f7e10a85cb0be14f7610e89518b8617c245dc79110161efc4a98951117624a42bd86df08e61af426853db89064f660d487a70b254b269648952a7af13b46b053d5816635829e9c6bd058d4efe2e693bea7a3010c94253cfa62e06f29e6c6390d114f2e2908590a793027405f53c7843a17c29e2c21d278717142f853a780864e9a9e0c85510914efe10a85f0a77b017404353bb89f22e3a9dcc55d08b54ede32f9370a76b197434453b3837a20ec42c53b1a52a230a9d7c7910af14eb62f687bf275724c448252e98d9649e4974929e910b221443353a9809a4e9e31e9284a69f017499dc03f0105017602d805d04014cc64188864a65f07b448b530f8d96134a982c03f016e4c0600e8082a5fb02b401752fb8d961b92974cd7508e624f63c8893ca5bb010c46852d7901a4b2e2d485eca59324242f652b782161c1c18452ab808e4aaa956c04725b94a9e2ed92c892c3089c95348e38656238a4afc437266107961cb81e492bb18b4974495b87324ada4acc20501c925363cc930490670254419494b8bc64cea4a3c221269d10fe215843e928b1a5c997493d8bba4c3a49bc039259524ae11092fa921700fc96b490180764bf247ac815260122f611692ac847b088411e42c7882e0b1a14dc22505350a7e112829e853b089414e4371882a0dc2130c22304c1097e111825e8587105c161447f885e11fa162c4170589090e1108242847f088411f42458442091217dc22705f5142e218850a8a0f10c4283450f8862143a284c4310a1115ee2ee857a90c722f443148b7917a22da455c8bd1155225e45e889690fb22f443e4851917a21420f6c90b03d9216e485885a9177242c47a483d921620f2427c90b109d004645d801090e322ec43848a191762282418c901106123fe48088fe91b7240446d48e592022392494c92b1251224e4958892911724ac445487b925621ea475c93d11d524c64a6894a916325344584889929a2222489c959122520d64ac883491e3256447848e992b223a2457c959115d228e4ac88a29243248449848fd924223f2456c921115923ee49b88fa919b24dc46648d7928e235a487c945121d20a64a2882891bb251446e47ef92c21fba4abc95b0fdd245e4af87ee922b25743f7491392ae1fba301c9130c0524464888602921f243c3014867922e180a432c9150c0507b643281ec90c7219c0f6485f90c607b241ac85f03d9004641a8010906320c4008482d905a0042414c82900214bde110862d25ed0f0e20983c2878b104c1e243c788260f1a2bcc5dd0af1152e2ef854a8a93177c2a4454d8bbe1532934c4ed24d11206217848088fb10bc23e450d886214322f6c5db0bd94e76116939ca6e71fec9b9537184564dc29afc3b126bd4c863349320849308a412453538d2e4d4a98fc437263d4c8e3839322a61b10dc98652cf88564b3a984c4132611092e114824aa62b10dc98a52c188664b0293ec5c124f94a46026929089ab17a426a42a1845a0a82152c22d05490a8e11682a2888b10cc222458d8bca163224cc4370931124e21b84928923)) (q (ReplayFast.packedGroup 6 0x139460d4c018bc617a461080cb982a13c461140c98192032c4144bef92421c5a5a4c5e30bca17a47a4957317962fbc6158c25186216645a44bef9e922fbcabc8f490bc61794ab98bcb180a07d40fd95811dda075c1fb83531801560620c8c04aaff1ec47aa4bef8bc62fbc2cd8bf097df17945f75579aaf239347a485e30bca55cc5e581d11e9255ccabf94a32af239347ac8c051dda0cc49488e74aaff55e47268f490bc61794ab98137179555e67a485e30bca55cc5e581f503f6043c0eb840b1e9255cc0878f5929460cd41908e751d820944abd86430a81528e2f185e5294555ceabc9572aafb1d742b7557b8bce1794aad55798e5e55d2abbc5e70bca17a422a84570c1e007424c55758bce178c2b755738ffa1fdc3e8548f807a523c970557187160eda9cdd39b0e3d2d2660f80b309ce2d22602c5e30fee2004602956d8f16179c2b74c059e92178c2f2956d1802301439c8bcb979655c461485a9185555c62ce85a318613016ab68c0103ea07ec205813703ad30067a485e30bce17946018c010b363014397856eaadf50ec73a556d9dae55b473a83290a6e3932ab6c30d2875508e0669422aad71ff43fb95698e721f42ab3d55b0a81558601e803b1cea4a44726548d8bc617a42f3948caabf557cab0556583a602f2ab1c5e50bd24c7aab0c5e30bce17a4ab08dc309c2377aab0c5e70bd213dc26f8dc4aabf200c3fb86e4aabb040428d555b88724c8aaacc3350485555e0308456aaab20343e155538f4e06a41f154ff8d224f9631794fe8de71bcc3c982fa97a701ac9f24bcd880e4daa5e5cbcb17a62f3297ac81725e955461dc82a6aa9f016412f554d8cbe54c2aa5c2cb04d55526aa4831f06423d7aaa4cf65066a3df2aa3c617054d551636b8686aa871fec2c65541aa3254fe472889eaa7b1ffc372553b87920a9aa9cc79b0b1954de307826aaa6b1a8424b5533903a20120c1c18302e60802a6ac6910db65352a98c37304d954be3ce87d2aa5b239ca95c845023954a63ac9468aa4f00f4122551f81f20c5c17d951f048954969d892e0aa470bec48083f30e3d548631a86ef04860be4a8fc89910d15476111825b04ba4cc2a8dc93b10ad546607c86f50a19545ea658916aa2b129434886b8aa27002c17d551192422472a60c4b32981543e17d88a110cd0246257843e80af088c0488057002154362b9850caa1705ec0455509835a02faa83c4ab259d541600b80250175540e00e80baa98b00fca625501802e009405c54ffa5c24b6c35a54fd802e009405f54fb8d261ae41f99352a5a71bb496954f98ec21c72a7bc23f29eb4bc435a54b5877652d2a79c0f7023953c63d894c6a9df1edca6354ed83a202faa75c617055153a63bf8682a9cf14742c948858d2e22149a954e580260932a64c2a329920a82a71c8a510bd538607f830aa9bf050ca3294dda572059aa6dc78b0ec21722a6cc6170e79535e35080a70551535625086b4a9a71a4c48754d180261112a67c69708fd533607b86ed0a15532e2f080cd03d952ae07a831d295520c6418886ea993183c00e826ea98f18c412292f12561531604294c3803a02e2a60c57d261952fe2a794bd80c2116aa5dc0950d2e1202a5cc045088952de31d92c0a96b000c002829f250e0beaa59c6c1058a225c3f754b18c820932a57c6ef01ea52bc17c889f1132210c496934ba6960472a57c395072e04749cd871ca95b1bf418254ab823a4b0c49554a9807204749618242a94f153ca52c65d08b5528e6018c010b363012a50c9210e39527e122871d293b2484436549b81360a82a4cc30506061824a4bc01725095256377871ca537010c94d549380be099aa48c4130f26244aa47d4150481146630884590a315236a4684f909be2e92a46cbb309c6370a28cc5190ab550963829424a9171e4c3df548990464f1aa43c7410ec5521694a8602a543080408292a0a90706a43d38590a75720349d540cf819e0344017408183360664040807f005d50e640c9438a90306343c983c4a8ff087c4a5547d8e8e05141b8547b87f60a341e354798b5206f2a3bc1430e82152aa3ac87110cd51ce174870b06c52fb62728beca8e322ac48642ffa50200bc17f8386a65b14842ad4c5d98ba4cb46a1545d89ee5172641c4f709be320aa37c4f71bd151b6103818f0b3a4f3e9e785ec9a830e640a0874306e131769968def0d5e36d24adc67912b5315662a8d410b3a317262ac59b0b523152a35c67719fd51a60ab855a97a7166c5e95467841605a2a32c7410ecd345e0a081431a2d041608481050401518e35586a71a9932362d285a70b323232a30c6ab1869517e0ce82009ba306741f14bad975a138c27d8dd0975b2efc2708bac9bab01e4a184bc39786139c6ea545d89be3742a2dc31d208d319e15286cf18cd5166a2c8ded177e139c6e85459a8b213f42748dcca8b32eec2728baca8af1b4c06f84d2a7af05149eb5445861a5114935457b8f2a15eaa01d4031776138c6e6540389f2137c5d6468d833a4daa245c48b0352500c1f1468b8d1618143465455824e04c40175453a52a1432a28c03f016d5126a2481a30605512697f94490609513e34f82a6a89b044c10181baa8971e443df48a9909e22a2a24c7050b21511e17583c4a88b03fc18153ab8bda4eac3de544391561fbaa20c51b0a8150fe14681eaa7ff) (q (ReplayFast.packedGroup 6 0x36cc6dc859d0ae631f472181d7264638cc3778603124249b4ab78e349787392472894b11caa1ec43fe87f70fa2012402b88010bd237a4ab095790b3a55fc059956f1c6a1e2c3b08bc2aaff0124ab78e5500ae1fdc4008e350f161d8464c5579809255bc72a80570fee20042f28e350f161d846f5556180925584ab7c34911a1558672a80570fee178c4008e350f161d846f84de99c92394402b88030fee178c0fa81fb0bca075c37286db192f37a464b54b1809252c2aaec0f90dea543a38bc7b10e2d51be29b8e22a8a71bb438e4ead9d5a118471f4de99bd216746f753a581fe04ea976c0f905f519be337890e9eb3193c02a827b04bd3d5631592ec9e9318ac1204f3d809a3cb61aa88d09e3b05e40414f0786d23a22776c64f0c9a395c06d8e689daf06142b74ec18db61ac2756c5e70bd211bc22b80611bfd3a5e2f385e90c9e193471780db1c7d39d62f385e90c9e193474480db1ded393602f80889c47179c2f48e9701b63c926fdc5e70bca557263fc04d11a130062f385e90c9e19345a4ce8f01b63c6247bc5732a310d1e32083468af314cc71e434786ae4a12080c6fd01fe0d1c18440578af23c1c02b810102b6178c2f385371c9a15bc3c18ed702c6388c5a4806111ed2d262f385791e0e17a422b88f788be3c72479c763116f24ec48a45798a66015a1e3c6ed27364b3202bc3c71e0e015c24d9563093a3cb21e3c057093617942f4931f1e5a127c2968f4880af3d6440187fd0fee178c2f280571e0e14b47a4851f1e7a0f1c2588f2d1eaa1f4437285730f6251bc6f343c78bca17a498f8f2d0ae617942f48d9d0bc6137c6d741b18bca17a425d857318fd015e02b81b12ac23b5a0d8c10102b61fdc2f185e710020e34064c78b0add015e7ac863325c2230c49080570dda03240d895790e39032606481b18eba04040bac15b2ae903267268f5900ae1bb431992e11186248438b957f1691015e0648f590c664b844618921117e226446381011bf6179c2ec85e51e7a10e49918ec100ae148c72640578dde2114319842b0642240407a871f0e3a080c0c786f305f60be42d1857907e6050447988f7114a22dc4318d4100ae0f1a064cf590c664b844618921118e211445f8899085604046fd85e70bca05d479e843926463b0411386ef0a3a3d242918e4d0642240407a871d040606c417c80c90b521c7a064c5e30bce17642f285e91bae371c0a29477019223ac42f41759eb218cc97088bf11ba1bb428680f71c9a05d45a4c5311e9114960a1820b101a4e942f6417582023d6431992e11186248437681751ea90d661d092be82eb18cc0ad85e30bce1ec4abe8716820304047968f550d22514c78384a50a4a3d246008f3d0ae6000c1ac8f590dda14340058005090205d421f435998023cf42928f4902023cb42b994531e0e3d5400195191d822d24726834706b23ab473a4003894a1a444709295119a230c2408003087d0d665a483591c993ab65a48e4d28a63c1c2928f4918023cf40808f2d0ae63d5431784a50d2200f421f88bf11824a7446e891b0902546404a8ec11d5a1bf407f830907923bb43db82b10d712d26a298f070a4a3d246008f3d02023cb42b98f55094a1a445a4803b01ee10fc45f88c7253a237442284812a32143408c811d012a3b0437386ed036a0c347568f591dda0f24a1d83051cea0eac1948ed698033d540808f2d28a63c1c25285e70bca10e49918ec10a46393401d80f5087e231c422811d061a0c8418e956f1eb1149660081011e5a149404a8ead011e002c0019595118e211408e830d0a5e3d641908333066a3b047768e7507920944aafc607054d1496aca88bf253a3d540808f2d28a63c1c2528691090214c472685252abe3cf2292d4531e0e00ecaca88c7108a179c2f284392646149476095831eb14cd60309334ab2b3d54a298f0702023cb4252843f00763002aafcf5528a63c1c0808f2d094a2d24aaf85032b2a388cacb88bf087e00ec0bd8e4cab2f3d54a298f070c5e040479684a50d2210bc2f385e9253a11fc25d8f1d01b6018474993350446191c4875595a8a611b4783559380aa20a2ac8c1d50fa5514e2998f590a3e3cf437681011e5a14b429a95911e923934467857301ee514aac8c51f1e7a14cc7ac81011e5a3d543fe87f70bc617942968f490fa215cc3d8958f09be379aac7c691094e15cc23e558d8bce17a4aab558b905e230aac4cd5d18c216746ad558381ea0c8408e558181ee0cb408e5527a5c25054a9341018bce17942f495831e7a560472681010a36185cac3c09d0931124e2f385e50bd2124c24880250c2e146aac2d52b118d56062f385e5086e560c79e93231d8203d42f4931f013a3d5424d84b109323c1c303862f00764b844638845023a0c3418e9580ab07151c75685e50bd24c7c04e8f55093612c424c86931e0e181c30b862f2b06393407b803b25c2231c46088451236047418682511cea0ca415683351dae1ae47ac87830f561cf2ac1c5e90bca4c7c2588f07169205ec2368e22ab03094473a4c018a6239322a3c5e50bd2151605386a10931130e37e83088983151c2a284c309824cba5a4cb490a6239342978f590a3a3cf407b852d1e0e00ec600849b259e231c422811d2af30cd473a9573861a0922615c01d016d300640187f70bc61b946008c051832136c6164c0589b2) (ReplayFast.packedGroup 6 0x69405f5607995633743578cfcac0b018422c56038dde03d417d560181ea56d2affc01d054957f605182a4aa63182430283732a62007c185555d88625572a7bc63129ed547e37a951e910b10bc44254af865a52baa7cc62729f11c5e3168716a5a70ccc9695521863e5482a7fc4a529fd52ae01c94aaa8f3081ca3c4dd584123752245c7a70915258619089609397081c4e54df78c5637daafdc0ed28a1565601c9594aa2b18bca8a54d58c4a5352a65c417299551a63ac94689eab00d47aa548187e652024a5c21b129525161128944926f088449b55f98086220aa69c10f29a54c3e06a930ea6bf206c9af527d8bca49f2749ce751d2557de232846b222957d602584b12791549e31b9526abe715f424b55f18c721dfc9c455ef8cb2196c402554b8cbe552aaf5c5bd2bd557b63a1836eabd71444af4c19f0b212e9e5d384f909c6371a5d3cbb509be2e9aaf3c329065a3e42af2c07d072a519aaf1c499096d492e309860b0d054036806847108ca3fe2806d24b08ce4032af0c06908ad146600f81510a315776aee95e109c613ec6e555e1abba2ea42708bb8abbf1a6424c55dd89f213dc26f8baaabb7019410055d9a4ce57645ce84e31b3d576627c84df1731575eaeb84f909ee13ac5cf55d7abae2ee42768b9cabaf13ec2778db481a3084406882009ffb48bcaeb8ffd08ca3fc2aebd5d7245f11b491755d79ffa3faaaeac64f04bd574eae9831f063a4292ae9d061066a4722ae8d5d123a60cd483355d1863e0c7485e522f88e2119c9174ffd88d6117c7fe55cfa84a0c22ae6c5e901aa0802a34c52128d1272e2ce85ec939327244e58620ab9723ec47055c98d9e1882ae3c0a50b02125aa93c03d2a4d571604d82a6ab871fd43fd87d0a73f17949cf55c18426109aadfd27f030d56f610381baab772044a3255b9894212ec6d055b780720cd41e355b58dde0be2ad9c33506423972a86c0f72a1956c619e8306ab5f03dc07a8ebaab5b179c2f286fb0a3556ae37e873ca58b00e49628242ab530ca464d55a783a24deaad2c64106ae0942acdc8e912715666320835104a156561948242ab0f243c3479586aaa32044a36546f80be17caa0cc09b266b0b2c150529b8792104273ac4651ce93bb60128017016d3b8e26d8ce49d2f0cccad74e83861a094273ad59b2b1a3a2c726c05f0bf9388e0e88d109c0b00e419a82430cfa1c72600c0430499192e44c8227121e0bec34795508bfb00fc2f9c0ed010d036e33586470c9e193406d85f31c0a4cd46008afd0af23bb42fe864b063e51ba2fec66b0c8e193c32685f31c0a4cd460085791c463a0c2fe946e9c474cd4ad54c018c9e19342f98e0501b60c343238e8b1c9a3bb49e8929b0c12388c19683211d0630043254e4d863a0ca432595a91d053006745875f86e60c1c00f95308c97179c2f495988be717cc2378e748be7193432785f31d06192c2fec0db0cd60cac19695ac8be719ac2fe86472b2a193432785f30c9714cc71145f381b6193419983351dc63bb206dc64d0c9e191c3358e9708d639d4aca8e8b0be6381406d85fd8a6a15e22f9c185008a393206dc64d0c9e569c711846b1cea036c32586490be617f42ec803318023bb46fb886910de21b446e884312421d7c28f95a48ebf03dc285811d0a1a1c7438f81430ebe1e44a0c4c018c9a193c2358e750a3e5694327864d1d2e11ac73a86472b2a3b8cad38e230be656bc2968c009dc73b8c1a4824eab5f06d43da83c69bef0a041214df58086393206dc5e70bd237dc06d8df4a93b527412155ad95fa3bb2ad5ce8b2b53017ca9855a180720472acec91b0d61566675b80db1d013a5e327864d1d065674abd8e971c0a566401995a501ee5682ad2c5e70bd23a3406d8f14ab3356643359560ab33193c3268e830fee20043358e230f161d842e495a50af204ccacc55a58fee2004335878b1d2e178c2f3810f26ee15ba74bce970c9e1934ac68e8b2b47017cacfc03f01113a5eace957b0c9a563478a95a31d2e567c07b864f1d06056c08e88431266569471195a78a6611ac73a55a58be617f4a7c559fab3e00e477655a382f65662acfc66b15fa00ec9a28e74ab3b193c326864703fe20041c3959d1d2e567c74595a300664dc470a55a38c9e1934acf8e8b03fe20041c3864726e2567474b864d0c9e3a0cacf8eb701ea3814ad0c1630c9a193c2f985fd08de047473a88430a6624cca7c8e22ab3f191caca559d8c9e1934acc817b2b3711c4702c5e70bd2385406d8e04ab3314dc33595978fee178c2f38801019156562f385e908a93a0e2f385e91d96036c7414eed8bce17a4776556f81360a92ab0c5370af14dfe0bc8ead81da4dfa2bcce5100ae15e4720957f2add15e62bc8e552ac2565402b8afd1c5a18ac1108e97085e244448d8ead1c7a14b472487b1094e3b022bcc57900ad561e2f285e92b0d565634886931c82151c71845799d5a15e2ac1c5211c8555fe2f285e909624c7aabcc40f016d2bf6a69805715fa55be7568e3c95fb14b457e55618bce179437686ef1c86556c71954d38a622bf2991c691121d3cb6112862529a537a67ae8f510f6e3bca57ecafd009a3cb40fa92910fee109a5e1cf310ae63d0257ec0570ffa1fdc2f185e703ea07ec2f285e91d2e394472480490c4a52c472a87d10f622f0c98f8e41085e1a442538afd15fe)))) (q (q (ReplayFast.packedGroup 6 0x256abc1c67d0cf636eabc0d09708da3dcabbfd77f04f60a04860577fa1be09cc89c489391263eac2358fb4912711c4449577daefa3f942358fdaaefb11c4bbdc46d240d030626280c0aef3446c8cd82ab24115d2e117974aaeef00e47b557758c62090abb9c62f26495dc67d382ad1efd5dbe8bc82ad21ed5db60999378aed7101c1f156c1ad8215babb4c46b08ca4772bb3c019004e02fabb2c28d284556f60c7859d2b79224e2369198858b0dc444982c4924f249c36f57638906133ab7cc0ab01624a029b5d38b2df24daab63c6770dbd144e289856e8f7f5b1c3df545da8ba37b42708dccaec357b40ef83c4aebf16ec3e8575d8b562e72badc4df170d5d6695b9528aeaf016413052cb90124b2abaac5df0e824cbaba9c10f02cd229e1cf96669127224c453575189ba372aba7d06d23520c7487a574d92621ee2ba5d73f005d5d26096936cae2f0bf4b8b83e0ae8f1144036574589be2ebaba1d5df096d530e00994c2a5db1bbc97653fd8ff61fd49fe572fae5e137c2758aeaae8313dc2708c20ae7f200c0819688a39f42d4894831d239d5bd621a96f4a9cf539c2ca573d8dfa0c1ab7ac4372dea5cee06a84ceae730e7cb7357379b7a16a463c57358cc21152b98c6052e615cce92b84a324855cc630386d4ae5f2bd426b8b06ae5b16ac2d18daeae571cdcae156f58c265bd2b94c6fd26a15c9e04c809704015c9602580b6ae472d8c26f8b5eae43019422c571f8d360a92b8ec0a30401049693f8125005d5c6e0a2970cae33070c05f571783ee0e1ab8ac013003a02fab89c01505495c4640485a50bd95c3e2e394888b9b1734a4449558f22168c0c789549ab716942cd8d5a96c3166c5b0570d8b3a063c953564f8872520c59254798b52593ca3c570b8d360a8ab84c6a90d56358ab83c04925695b862de96e0ae0b1ce43e95703845e0e2ab80c6590d0d5bfe27c96d2adfb076423390ea824b04940c353598c22185c36a4955837625549ac4a4f887210d4a948a4eadf70e1c1c2815304d557f61ef95fd07c15be60d282a4accf203408985a92ccd345e68b92a6adcf2024b7356f7821e06e2b73c2072dcd5bd630c86d4ade7089caae56f182265372b77c04702755bb6115822f07095bae34d956eadd31fec3fa87d2adcf0fe4b735667840617b4483890510962154b338166adcf16a438996d10bd95b9632c8682ab931b44ae456e3803600a405f56e18a2a57a24a5c5c312951f7e3ef9698947f10e421a8a4f2a5228fab6fc9af1362188252fca5d14be188252bca5514ae1882b6ec013003a5b6e0e380beadb3447c23191188fbf1d0447489390ed51db633b867d19551da63b687df0ed15b5e1cb9612adab038410056d389be2dc2b68c907120a24ec49887670fca4d62b67c09f05495b3627584df1b495b2e0fb855aabcb0504af256c98f22063c3de96c792aa06eab5fd6bf0add5b16b628d3309ae34aab62c4eb09be349ab61c0f725895b0628f855aad7f1444a9456bd8baa1f5a9e0d3c102c95376a6e8766ad77138c2778d26ad73009400f80e0ad6f055c1c55555843e50e2964c203101216a49649554aba35744875846903b1152e0a2854aad6b1fd43ff83b30f155aa627e96a8ad670eb43c556a989ca2dc2b27d3170bd9574e4088cfaaba35744ae996a9226107660ec964ead6342f4b57c46b21355ab60898166ad57018426756a986420cd487756a788be4462b52c403081a0c22b51c2112b995a8627084ed1a4d5a660a19698ad3f07dc1c5569d828257b2b4dc11327655a6622496978e821532ae9d5d1206543aeae990eaa767080c9d98166ad2b11bc2349114ad27044c0df5691807a4b82b47d2a902b15a363a183990ed535b66b68166ad171cec2208644ad13041c100568581aa5a12b43c4e109ee34cab42c099013a5734b2284cead0718e431d8ff4ad0311c48c5567f8a2215baadfc60d0c1656fab3ec4a5087d59ee40892b982d24ae43b3567982ae0e22b3bc4f716ed59d62369018ace700f41215671a032490c231924eaa9f195caa7566f89f613845b85643820e590ab36c4e5195158ee3c4963aacd7063c6bd944aacd3136466e55498f121a2a0ecc2312a923ddc18e8fc683830f241b041bf837e07640e0566783be06eab32c3352a4d598e6b58b8d09ce35e2b30c56f0a3a156ab2fcb6516be59762728b62acb7019c1365659a1ee11b47bf565792a215ba875d12120560c848755635813258d2b2ac1d5096d16fe2df87d0aca701ac135563180ce58c2b28c6a90d56338295dc74325763752b27d5491f212ee65d58bb909b22e7ab26c71328c9592e0ea80b6ac93400480d84611fe9591e0d4819f08215916034855508b5590e1e58308ac8320243898766ac7f005400e8088ac7b1d0c0a0932eac771e0c3224c2b802630aab16d0f72c5a3dfab1cc39f193558de1e495c4ac6b071405b5617808e585ab19c7b11a6158c61bc826cac5f02640e280bea6030054980562d88c643e2b15c0331f0558a61e782a6ac4f0e641d08c9cac4b344c3538d04ac473274656839917a958860ea80bcac3f4aa409d561d8b9e174c05e561b88d211bc91856198e264802b0bc1d10276009405b5615820a146ab09c7430ed558460309362ac1f139c69a560d89664c5245bc8b70ed5249e49d892685af0b5c36a560b813602eab04c3e31ba2) (q (ReplayFast.packedGroup 6 0xee477c935b1d4103f63768f090c1a182c2ee85d90bbe584403080411e9e00bc07880fd0a1e23844668d511df2131c73392a89e9f0184b0885d901b202640b5959e9e23183430585dd0bbe4a7446e8d510a1e3be4078809d005d3c3646e85069ca737f4784863d1ca6398a73dc0992e4e399e0b580eb2675394e31186050bba176c291854f1c7652f45e983350072383c74382730a3a090c780886f0f6223fc2d64dfd88da117c7298dfd1e19380610e80849bfb18f42ee85db1cce380401e8e7b1c32148c6fe92cf118623f428e8f571c3939ee2ee85df1cf5399e31e85dd0bbe3d3c733803d1e223c4c73dc6ed1cf610fa788c03d0c0e17742ed843f117e230c94e88fd1aa23c44a608f171eaf1ec42d64f4f8c0a3d0ea5e8061007e3cce076856101093c8e01780eb25513c3631e86230c0a17742ef8f1f1cee3894a5e803d0a9e3cfc37692e11cf74ec42834e538c1a182c3038605093612a4255849d1e963c7c7128f2f2c1a131c01f80612c8a4c3404e802f273e0604075808491b3236472998351e19394e46c8f5b095a14b47a74e29812e027494f4d518bc21774348847c91b3354472988d91e1a00ec236846b08be38a47ab8f230cba0184a5e854f1e86142494a88c325c2188c31b8e7b00861a242b2808891b3354472988d91c5211c47ab863b00963cca46ccd511ca601147ad8f330c0a18ec7ab84650db63c8c03094bd0a9e3d0c284929511b13cce7ad85e10bba1114258851f1e663d0c348847d251e142246cc5e10bb6236427f80e3010d14262ee85df01ee14226a8cd51306560de41192fab06b12ac7ad4d5188da117c7148d511e4560ce29a8f0c85f31bd417c44818d221202c18c7b30c5a1aca9e8d3d10c0a4fd2c17c4fd09d235a2a6bd70b29ae4a7ac16c2552c260a1443e8942b0571d3c4024359841201dc1ac5535814e54d2c11c06b304560a6340867f0c41609e3a6878ab04307cc26956d98032009c05d50e9a1d20cd418f905ea32346448cc84691f555a56c1096952db160965ad807917ad608e3348458b0433e347c184611f092cf603e807b1679513e1e8944ea1d340a419090e8b03f183c3038688b03b5094182549f8c6a527a855d0b72132128c85547038892372237fc7030dfe2012c0dc3490495606632f826cb02f1be437b8804b02b08141fd81bcaa7f1bbc07c95b52a7e142ac09c79d07c9604698687a50d420f8abf9c7412fe5603e3a587490c41603641083b3300d602e3a0876a875f0ebc9fd580983fa134ab4bc1432d2d601e20595c0ab2320543e8476f804e125a2abc0d50d964a7c98785e9042202cc2ab85e90d96601a2abc6650ede49cc98682010aae49f23b7c7f9102e181c37286890ede56443e85807902e2534402879b2619155e2ab806908b5601631989010dde4e6ac01c4552e6a60063328804afff57bc34157fd84560b72bfdd35b05b901960328456aff3052c0c341178072090c9618116afef10dc21984b6afeb1b0448957f38cee1daa47dc8fb0b615fc609781d6afdf021c02d806109a55fb6157910eafd7116c032929eafd3018404357e788160ec4ae057e58e5e1e2abf1c5d30fb15f863fd87f10dc95f7e2e997dd8e721f62bedc6810cfe1e5a090ce7500ad046e090800502355f666f18def0b46323abebcced2fab33e42d18c44aed35da48f1845f23d556de31a95b6a5a718b496942d78d360b5abcfc6372f3d5dae3ce976aae530d14b94569d87325a7228cc7510a3137de01a8df6adc31e7cb7056798eb259e2b29c6692ca51a36204868c8983178426052a1886a4a82a87c2272a1d53ee15794faa967105ca59541ba7d2506abe9c8110bd95f4625091deaf9f00fc9e457cd8cb218ec34353c989664f22be5c4f109b62c12934cd271a5613946964dcbaf9649a46e584df1b415f2e9348dcb1b695ed62768cf4acd3117c235920c9b9749a427584d71b953b8e33084c52c0923ee47d88c08b0f02942c381aa99af59a466b84f11dc533460c7818d19a15eaebda97ab050209cc8b446638cc609a2be4d1431f9209cc87a42d78cc60b5abe3c6592f8b18f434357c3a2020ab48c0517d8d221a4c8be57c184f23e6a8b5cfb504f23e4a7d1d16b203209e47d1516b850609dc8b5514fa29e440cbe08f8ea29f453cbe082711f45453e7eb8273229d59b6b368caaaf8309f413b90ceacd3339cb348cf4acdb59b46514cd799b6139466b57a7af4e45ac897827320315e9ebd38f8f04ea3e8abd3c2812f4d5efe03e8168af7b1384bddc4f719c95ee6237846324a130ce33e867b18655ede2af8454a99f0254a6757b59f3e3e2c13a9012af67086c2069366af6309f41399150af5f09dc86857ad80b24cc2bd5d12904f6432abd4d27f27195e9e867827b225d5e9625a87d0af2f43347d08f8d1ef209e47bf4fa1af2e09fc1388fa0af2f5e5c7ea50cdaf4a0a0c13b827d21995e96bd190c504f64402bd1c28104e64532bd0c49d0956401abcfc62f0c5244babcec62b0c6218dc9215167893a459abcdc66304d55e6633182d304d55e5e13a8f96af2b453c1569134af271bbc38f57919f6a09d47c9578f8dda1c7abc6d78d1fca3e0413a8f98af1b5e34887827b218d5e36139828122a95e26bc4978b89d613dc57b578995e613b459457058ff61fd42069704af0f1b3c986973aaf0b138466b495b84aa) (ReplayFast.packedGroup 6 0x5b94465c65d11951ab63a885d90d591d462a9845f1e251ab636588251009141e24485b9262913fe2dc8489262a23642be855d0a5a3bf446d88df11ae16ec2b0850709fe3c22352c65b0ea2188227fc5db1832178435286d709fe038c03c808b1c1d1a962ed8c5c8a0f23642be855d0a5a3bf446d88e50dda10c423e8f050b76157c01885db09de13b42838683164e37bc3238f090d5a1a9443245078afe1574296847d1e0a157c2b08489086e00c436585070fe64ed4465d8092cc1141e36585d90bb657bc40287510aa6188498789988913141c244848d1196157446a85e10bb616ec6e786af1a6523562f085db0aba367a465c47d1ea614b4784845f08da3c7cb088e248a0f11f42838f530abe607a283c8cb0a1e141a465c5e10bba176c24288a18aba371a287c5dd0bb615742768dae8a0f23642f085dd0bb2176c2ae8de31b8e12146d784ab0a5a147477e88db09de23745da892d261e23842a9894d0bad11f646c85dd0bb2176c335847d0db611ac727850f1142141c24d84a11df2232c46a855311f21a7434c88050bde499c24684ef176923e62aa85d92c1a4c3426385810402073c05e48d59df2177c2ed88d5261a16ec2d98de10f66588476f48d58bc2177c2ed860f0d32233c246845d1b8616dca6148cf8bba177c2ed8dd71cf63762465c46b08e203b470745079142143c72788d908fa11ac4658ef90a0e235446e8e870a9e3812283c46b11963be404e84b30db617842ec85db09fe11c40718e0f00c200fc99d80b9030205c428381d5038e080476f84c70f663692465c46b0db6189c2f085d90bb635447a188cb08e21ecc46b8e0f1dbe13fc030803f03aa038c04280b7030205c4b9348a18a5a143e01888cf0a1e126c960450f919e11f436d88d90bc2176c28785350a3e391c79b86ed11b6237c46e88d7125a13fc736847101c63b4c9f68e1c8a1f11c446c862708fa1b6c3d888a11c9e17842ed850f11f223f447f88d7123a24cc27f86b101c617fc9368e19008a0184042851f030a3b3a467ce4f11b211f423586db0c4e19ac2ef85db1e0212b445087b11dfa3d0c2a78ef908e2383c77188cf1b5a36a46d588190dc9393e72788d908fa11ac2328ef51e2e12b44508e709c9f11ac232852d1de938162ee85df096615f46d3447d88fa11ac7844e01809202da467c0610bba17642ef85db0a9e52fcaab86110906131c6eb851b020a15a400b8e0088fb236423e88cf252a3c3223ed28f096a3d2c2588f2f0936236431385e10bba11f42ff846508e23c7c71285350a3e01847278f3f2a1a239c46e8871125a38147368e771eb63b629d8c28d1a714be64728932a5a71b2c268528f806211ac9608f089eb7061471d4e6d865a53e2018c8d90c0a00c431d8e6d1ea611942388f1f1c4a3a8602280611d4139b6736863b0a3e3cec7ab852d1e8d3d0e3488d51251a1ac2738c51f1e25386628f8e189cdb11c423286430c4639b47a1852d1ce13d0e28f86051c323d0c7894e718dda236c47388dd10e224b47ab8e050a6a391a736c52d0a3e39c47368f57895a22827a7c5fb0d613cce40e86e49e4702749724f1180c20222786c8db0a3e3cfa76ac0452fd13ace2639720806300c446c4ea19e6652f2743c8db1df939ee2f786e49ccf12b47844e63808e02ea6fec09d017520f619a8df68a0f17742ed85c1277e36ba07ec2b905cd03ae41e80e48063183430586070c4618142ee85d90bbe03f46fe846d08d6117c7108f1b2c0a591403094bd0a9e3cec3768507252a230c729933b01aa03ac97092cf0062392c73d8f2281d7126c254849d1e8e3cacae380ea9ca7177c37685dd0a0e239c422815b02f606147258ed5007656026fec0fd1e0a119477a84711bfa383a71dc043011137f630294bd0ac25814030860d0c1637f499d80d50152084498e4dfd807e1814a5e854f1dfa1bb403096450bc217642ed8e3b09363c2436d8f1111aa13fc07180b71bfa4cea71dc6052c8a1764076803f017253146fec1812e4d03ae07595cc8a1300fc98684c7013a160410080eb017103f63038dfd1e1203f425684a11e023be4a608efd11b62374496850911c3074c0ea8e3b25a63b7a284c60729823bf446d88e710e22114784863d1cc6394c28493c91c1e00c402388e100fa38ec19a97749ca724dc2988e3a91c300c40238e3b066a53ca46dc6ed0bba177c28340fd9bfa3c2431e8e630c0e03f477a84671c1e2384434886f10d64a7446d891b1aa23be42848e5309f617d43d987b11dbe3c040ea97ce9ca717842ef85db09fe1b5c076868b011615b42b28bb291c33c2431e8e630c0e142449b8e3b0a623c0445085231df922862ee85df0dda143cae585068a1f17742ed8f568a1300fc2ec82ad05623a8476f809b2b8a242c07695fb033a4ef207ecdfd1e1218f473186231ca63bf437680fd1c760cd407b85090072239c47088dd108a21c4466892d259a04741218d5112ba06b403e8ef91e025f3c70740fd9bfa394c77e8f090c7a398c30386230c0a03f470780352c8a143c0358e8704e6228443492f90482090c76f82ad063e3a84b1b8eb291431bb42ee85df1e19143e01a86ed0c1a182c31185d9008e3c4443492f91dbe0744287802f01365c9c7508177055a5bbc18682448a1f1bb42ee85df01e203fc2878eb311ce238418f88a1119a091417d8d51055a))) (q (ReplayFast.packedGroup 6 0x1becae444c99c26122426485dd0bb6078c018870b0fd617640ee81e90fc613fc39587250dee15846b98de518520e7ca6e92b9022601e44028c87176a1b2c059850f1bc513fe70984890df2176c2ee8b1d163e572427f46f9806217742ed863f11be12dc6d744ff8bb6122470985dd03c6113c2648b1d163e00c42ec929f01aa20145da874d09f6378c6d68621303e4bea264ce130bb6177424480310ff64a7c06a8bb509de36bc29984b68913078c2648511091113260f18e13090613fc0fc84c927fe369a27fc483091a078c70980310bb623e427f87f90ff61be43a880190c1a2bcc2228ba48ea310dc01885db0c4218fc31c8dad174a36d439d87310a0e35746db856100de19dc60c839f0ea113fe0f185d90a2216440fb84ff100a154c26941e39c2600c42ee85df0bb6375c5898b1103c61fa46f087290f361cdcae48d83091a188469c88cb09a534e62ed85df1c2600c43f48de10bba375c0f1879b03f24f2a3f4ce130bb6177c0f187e91bbe17742ed85df1bae34e424184ed1b5134e62ee85db0bbe375c70e80308fd3078c70985db0bbe2c442ee8dd70fd232140cf8d3900621b2c6d681e31c26177c2ed8da925822c9a70cc3ad2b8134e605a941a8fd300c43d581e31c26176c2ef81ad0fd238647108d39082138862ef85db0bba375c0188ee90b5636a42418e1d8a42122269cc1ad069a0d5c69c8d5585ca02f269cc5df0bb634e46cb85dd1bae4f8493c84831aaa036428a828d0542594c73f8e5919d609c474d4e198bb6177c0188e130bba375c0f1948327b6149c5938da883c7384c2ed85df0bba375c2dd85bd1bc232140f187e987f634e20f1c0311c26176c2ef85dd1bae16ec2de8c851bc2165c38587e903c607743f18d7b9af61ef2709d47f1c1f14bc0184e0583521e9c1f04dd9876a08642134dc58cba52f26d6c6390dc92e3e23684671de9141e5c785071e09369e06a81fd0bb220146d68435089e00c42ed8da70f3e18e437295d69b5b156c2c284cc9b4f2bcc27789989aff0e342134b8f88d611c47074b27971e2c9a5d9cb6309ea33d25d8c39925712e962ec8b8f100a15fc5934b8f8952399a47cc6d1089e134a470c8f908d6119477a48df806218fc46f8f2f093a3c2246fc4a109563be20d1c1a3005d236e365970091b307e4263859491ab0e6495d476f8ede1882467c4cd099e1ffc450c1fd0ab5145626684cf0ff62e3a244c58d0b1e1fec6bf447d8352503a018c8cf08fa17742ed8515006215842af88de8063233c28a847d0bc2176c01885610abe308446a8dcc806300c424488cf0a2a176c46c929f099a07e406a84350a9e22842c789990b7213bc57948d98062122428a847d11b217742ec87f50ff61b2c2af85112ffe16347958f3b0a5a236c78280031ea514562ef85db119e12242f08dc3254a35542ee8dd708fa00c428a929f099a035406c80dd1766116c277860f0cba36a42dc93d91b2e0aa49d88eaa8a2b177c2ed8b110bc2370c2ee8dd716261fec36595c91bbe1454276858d0b7236a2467c55d091251fc2d985dd0bbe233c2e18da6919f177c2ee85e11b8213b42778dd925a62ec2450c4cd253e153c22781f90b2a1e7e3cf87a30c4117be365929e891322842ae88a10bde122423e85db174a3d1c4708f050952233a470c47d174a238428f8f3a91c3122423e8ba511c23d1a5d2c8a10bde176c5d2847d119f15842af8c191b6e233c66d4ba58bde2e9425484ad296e3c226a8c6350f6a0cc4bc74ba58bde52dc2448b279e0212ac7a548a1964e17742ed85df174a375c2468b110bde36a4244843708fa00c44508d510c4219747a384a925823c126a8c6112dc25c5422d4ba5891251fa4a6c5e10bbe366c2ef85db0bc2370c27684ef1b8a52245d245ef8bde120c4a68b278912177c2f085db28fe370a4a6c55d129a17bc24185e10bb6157c6e6494d8bde157423e85db090617842b08c2111ab233c67245ef891217bc2ae88d491f33c6c22f8f0491c323647ab8f5291ab17742ed88d5091217bc23e856111bf30a42ed85dd1bca33b4467c07d119d235e06a84d291ab12242af85ef8bba177c2ed947f1bad12262ee85df0bb612242f788d50b86375a46ac5e10bbe176c2da84831b85233e1d087508bdf12242f085dd0bbe17bc45085b31b4e370427684ef1bb24c3c5d848a18bc2177c2ed8da91b8613b42778ddf261e2eca2f7c4890bba177c2ed85ef1b5216cc6d345ef891210dc23e80310bc217642ef85db0bde15f42bf8581114216cc6e18b11098e13142778bb311aa3cec46784ed1bbd233e2ef85db162200c42ec88cf301e54ca467c47d11b215bc2968f051ca6233a46ac65d2c8a080410b856f301e4aba467c4ab08da3892465c5d930012286307848d08a917be24485e10bba17642ef85db1b82375c26285ef09da4c3434e88cf303e1dd440247518fd607740f487e3257913fe3ff84c50ab5122627f848909664c32356c0611c7514262f085dd0bb6228227fc55d09fd141e2368e2089ff142421b848909fe236401885b90a0e14c42b0855f0d5a236c94a88c30ea216f422f846d276a4c3ca628e128a1316f4283847d091213fc2dc85d908be11b478d8e210aaa14223a8c47d00622364bc487511ea6541c72547518d065b9435288ca8d5b157c2b0850709fe15fc2be847d00623cec3a886ad0d06) (q (ReplayFast.packedGroup 6 0xa7a73fc4e71845249649286de9cf7052cb2d4e779cee2d6403e8b3a9cef01ec03c8bd49ce71d64b5b4b27964e4472738c2192ff1399e31e932a9cb31a742bf84969ca7029c35082a49c9f0c7c198833520b9392e725831d065e46ea725d08d062e41aa1d7c74f075d39260a094e32d3921fe15786b910fe4d4a723c18d07e606f271dc5a32cd53896365845109a537664108dd89c435d649684e1f9036103cb5e4e1d85420364a6b4e19aa122402709c6110c121a22707c5e7284d378ea12830a878706341e14de185a209aa6efc3cb0615134610e809d09a21b44b424ddb8d22128435c4c05859654dc45e4863882a050443140cb980a032a448c1f707c1222644488908fcb1f941e24dd790225c6a6e6c27704f61daa6e1c79d26510ade35782b69b830a8415180251909369e13482670c1e57fa284c3ed0a11365e4108e189b130a8404f971c9b0f0fa414690d49a730e94b3c4c858c1e185c18496fa985330a42e483a1197530a61cd839f19bd2ec62e3947e938b27144e1802e85f303e417c4ba581f254825c7d20708ca480a5a4d68f04012c9e11890e9238a0c7484d4b1d8c5e18a431992649623518c6a486af1be5253630a860d0d0924a6302845a8d07183c303868291f308b4bfe48e1829e5a2446fc74f070d236631d93b4809f013c3218444919709d4a5548a18efe4f3239dc6930d71013602688828df71cec78186fb268a39ca392c2232f591bee39280570df61cec78188a11e32563470f8f5510d6246cabf8f2929aa3d32450c725103f119402b47258e4a178c2f487e91e32119c70f87ed81da57723f4c5e70bd20772398c5e924d11c9639286311e991c9640187f70dca1cec781957f1e523d3434887310dae1beca5b849b0d6a246448f872510e2387c01a82408e631b5c39d8f032afe3ca437d85e70bd21cc4a5b849b1e9a1a4435a89190e4a387c139846716911c9639d8f032afe3ca47a68691085e0884ac680ed1e325234225890f0a661c947a847e389d234ca3a8c4fd19c91bee37d8f030e7717a4235845f08da015c78c96111c3d1bee29986fb0e763aa237dcf510fd20cd437d87510a8e3ca421787250c6a026c3f18ebf103e226432582fb0c8e1fb41dc93351d1d207e04d8335007218d441f88690486228440f88bd1d1d228631a8335007221a4121883f0fc6026c0ff88010c1e181c40f8e8f05964fd41348e1f070e0a0402b87892711207e01c86fb04e6387c97195fa8fc7026c19a80390a8e3ca421787250c6a0884abd83c91e720a9c150868f0c1e0b2c74787ed121e20fc43492cd048606b413987e28fdb179c2f4865708aa3c623f5c635293a5e3a3f4c7511c92151c04d804703a202fc29a84b68fc757ec70f47519dd60ac47a6473b855a3d3237dc0f701ea1bea398c05704ea39d2392c6ef0dda1bee75f957b1e711be6376850c8def12c402580b88b6b2f8462381131981143e20c90e68a130e4c17587430f26142449c96408a13228c45797608a0f16a410393aa89ff067c10a85b703ad13261d9935c83c71cc43928620834f081c9e740318bbe17742f081e3006214246e040318062069c2da947e83d30d0c96841dd8cba11520d3c031034e15740f1894c834f16cc01841a3834e068a018c50f0992177c2ed85e103c6370c018870b0fd607740f487e3304613fc2a985610abe30846e686f70a0e01bc95c838d073259e46c346f78bc217742ed8dc7160e2c142ec865d0f3e4d34341450f8bb6078c2f085df1b8615842ed81e30bc2177c6e180310e161fac0ee81e90fc630842878dcd0a6651a45c78bb11b0d143e2ed81e30bc2177c2af8dc289ff14cc01844c9806218e431f860503c62384b0285068837323c27d8b5283c7143c0f18031083614bc974441b8062078c3bd86f70a1e106c3fa87f10fe61fac0ee81e90fc6177c2ed86f91b522bcc57a870b0a421584af584c9091213fc246844f0e76188237cc0310a6614bc593450f83c6209c2ed85dd0a1e1be42ef8dd70ac230a41d08cec8df31bdc0f185dd0bb61be440d8de68df31be437b81e30bba176c4128de30d5234f237cc50f0df224fc49486f703c61fb42ee87e30bb62094b638de28df300c438587eb0fc61d9a37bc82703c5143e0f1850f0bba177c2ed8dd7103e376a287c55d03c600c42ee85db0ef6379220dc1e3104e106c0f180310ef6209429985dd0bb6177c6eb80310c1218443f581dd03d21f8c341850700de15846f2870b18524ae4395839f1ae5106e01886fb03c61fd43f884c90906383ca4185912bd207dc41380310e521cac37e87f30bbe176c2878de11b5232146b88d970b560fe475e8ee905d6362420d83868a1f00c4392872b0e161fac0ee81e90fc6176c2b08533164e13fe63b8c191aba36dc1cf96f08993133446c929e8913228426941e39c1e00c40f184ff089e132470985db0bba122458e87e30bb21fac2629817163e1c2c0ee81e90a6615842af8b27185237946d784850c4218e439d85071ae601bc1cf92b889ff17742ed8e130912078c018870b0fd607740f487e328d2362c27f872b0e4a15846b98de518520e4c2998b8f257113fe70981e3091217742ed84ff09922c7458f80312b92134c0fe80d5176a13bc6d784850c421d5499644ff806218fc31c88e08993384c2ed85dd09122c7458f81e300621be426488cf099a) (ReplayFast.packedGroup 6 0x27cc0a187410de64a8c4f046f38d8a545a088c0290c324a8c15287db000710cc21b84390ca21e343c987910f1e163456b8b2313ea27341ff92c902224814907921700061432260c2a90e1614bc21984371e8e130425b86f28983043c4068435086e13043d685ed041a082c4b880b305ca5cec06547ad9e8e20340148619120a24c495182a51e5e0674b2387bd272e1f6a32ac19d1e5d13067a3880d0c3a182c01486190c26006c21a96df14a6082c3c885ed120a24c43dc97f725c602ec5238a5b261e136452542a98e160c3429782a91e8e04dc26087ad1afe421c1ab86549aff3d1c2cd8a528f5b3d1c01486190f5a166c9518a7f08163cbc0ce8ad7051a0a948244ae1961e54a455e47ad8816421a260cf47101a1c2c014861909820fc495182a51e5e067456b89c10f22166c10590530bda0abcba68904898313047a3830d0052186421b843914a6166c85790a720ca1bd4943950720a513067a3870b061a5ca426086548de7166c2d28aee8cab203430e860b0c3210cc30984372dbe294c10587910b3617b484a90a720622414a938931094a1ee2260cf47005218641f892a3054a3cbc0ce8ad70b361f6a154c70b0bd60c3421c853705520f9c1a1834d098249a4857906501f219443c895410de5194628393ab041626a2260c80d086a10dc21c93e90b1a07dc3fc878d0ab60e1c28389f313d226a450081430e820e6410594dc855320342f58435086e10e41549083210238dc84290870b52446c4d493e90b1a082c0c481f703f21fe43c687fb0ab613544f984c113e10aa6406870b0bd60c34219843715c249a484a90a705520ee432889a913ea082c3c885ed120a24c43dc84a5096e27ba328c435214210dc8538433212a10e4857880d0e16176c10383fb0bda240c48289310ca21ee43c88a528ca3391418687ad0d2218bc252952720620d1483282272aba194432a8912855317ac934880d055227044f68ad70416063c98c89ca85535a3c21b85eb24d2429c2199095101a1c2c014861907e626a450092a304165f4c154890520a624c41dd965b20ca1294b94952720612b864068435086e10e423e93e90b1a07bc0fb87f90fe2156c57083f3135228046bf89f295c3203457089c115aa35fe3a08143041635fca6e568f87f60fc44f65689ad4a4d9ab39c9a529162c32b35c59d040e2034b64565b8f72591e3c9879115ad590620b960fa5462a0ab06c6bf0d8258165838f57150557fe2e389f0ab9704cc1d8835aab3f567c2e885d315fd567e4f785cf140956064d08dd912e154e620b92a314d554960fd880491ef00f431b84a32a4a23daa9bc6372ce554ce3a78384a6a721cca6b528781f20bee1dd82fb250e4d4aa97c19d07b951d611086310d2251d4122548f8c6e523a130c30706ce0982a90c0292bf5544e406970caa13503c1735507a5460a92a7cc0350c6253d412054f3943e112450e489185fa0e141c187f91121538e31b8240a9b31b0435f8a771eae2baaa6bc6572ead53563fc87d2a98b2b24a948b1aa93b292c0668a36945f28cc5088a15145e0e4cb73548d882a105c537548b886a10dcb9d54898b764472a1fc3f1287d518e92684612481509e0d696e2a81f10d421b8f4aa4d3446c9348a04914f2cdc5558a5b16562ccc4e889fd07f6229a9ffc433086e173c25b52a385be4a8a9e7c5bd1e8d4ec67278e4aa5c71aa43538a46a5474ec495192e31eae4f3c95180290036174405d53db86f609b29e7c9f105c213a44fe53cb84660fdc7bf84191f014ec60d68f5aa7332abc551880b0d520fec71d535d872a2b1299ac435087205040a1932d95824caea948b12a5c73d5c014801b13264b8c4cd82e1133e02dc2e584db131d4bbe354948aa5d307bc21352e39eae264c17084e5133d4a8e014801b25454b4e9698b2d10262cca969c80f10222caa95ec5370fb14aee9cb861d0c1618642198613086a297c2e48a2f04665a52957d7a72f561edcbc652a3afee02ea947c213081e4d9a934d269166149b64f4952913e549a62ce8b24a4cf0ecc99e5189901e19e41ac5123a25a43b418a90fea23b10dc21c953889bb13cc26e8b06a237446c2d185a9163d446e4fc859b13e9445e0e88540a1df04dc2a050e9a86a3d6e014801b016d16de2db8f469eaf1b4c21a843701be13527a9c1f703e2075a7a8c435086e1b2c26a4f4d8fb648848c482ad22191f6e7a687db22553d3615582b123493d2e36584cc9e8f067c9f44f4381be4a8a79fc20f025a075a79dd083210e15cc8424f39875a1d3c1c3838503fe054cbcc88049e6f1d3c1c293992df53cbe109840b03ad07060e083649e57083ca2f4f298936549a78fd11d23ce0ca484d4f1b802e00540e481aa9e33422c888833524513c5e78b83311c953c5e78b90370636408a78bc319066643ca789d64707a64d0a786c56329793c261d593849e0b2054bf24f03814a1262780c5850a813bf626f8d78964f43a45934ef982820e64a334ef5ae4e5b52775cb792c1e350a774cee9223612748914ee98956128488b4ee38c0e536276fc19f0f513b6667384e719e91cb6bce979f2236189488c47238e461cb43104ed399f60e7c6604549828605a497785489d9f1d343ac83b69d7f206ca974ebd854a0a8434f83e09d570744b774ea98956128491a4e9ba0660c648774e8f8dde0bea743c3bb2a26))))) (q (q (q (ReplayFast.packedGroup 6 0x109c1c6852482bb2034103818f28f104f60c7880d040e04f41fd9478827b4a8c2d48791101a063c0c8815f0b52203410385ed1212176c951897d027a05720c8c61d0c1618643098a5e82bf081c2f6890d0bb628dc20b80c5254e218c0a18a3e82bb0b9452d413d946e105c3608931122d03ce08880530b52203410385ed120a2154001802d004600a400d80f3138a04f44e6818f027e0fec4d8413f901a081ca3c413d886610dc21c847d0b7227042a083f3031a043c0dd40f38b52203410385ed120a21540d685eb086610dc21c849b1c8e270423e89cd0bae063cb7b854080a7000c0168023005210cc00d843900a626a409b85410ba213ac4e24053800610cc21c8053140204dc2a085d109d62bea029c20b0222203400185eb0bb610cc21a84370872014c423884b11d2241c2f685970a8204dc3d6911b08fa4fa42c6851513da07dc3fc89f12922156c25f969713e5014e0888003086a10e402995290bd615ba029c05307420e6450a4053841620342ed8429086610d421c80f30a82165c2f68907120624ec02988f11df205a44f48969027a077c0f38143027e17442de8ab915662af42ad879127c64ebc39f891308ee05743b3876b0c92142c388948481e7043c09b8167028227a2029c20b101a176c1868429086610e4452805302ba03cc0a087432d3a5a346a081670ece089c07a862704f6193c02a810f00664b342a0883f0b2e21cc44c890f0bda57540c889030d865242079c80d00a60574475830d086610e44f481370a82165c2e885bd15662af407980f70066047c41f88dd0a165a5c234980a82bb1bc4386876681e7082c40685ed120623c421a84370872059c292813d03be2ae49f1855b08ea1ffc55b807909aa03544c44053914a082c1868433086a10e40298167028227a409b909308c6427a029c20b101a176c21484330872043c01985410b2e17b4481890d00a603cc08f883f1132057c0ae8197032a06444b48071105106463a1969d1d1e1d9a0afc429086e10e423e85bd13da258c4f481932b263502029c8f10b2e00cc21b8439275e057423e85bd13da1eb44f494910ed65a744318d410582192407a805304f6097c08f884310ed0576219843508722af4b46846908de48b2088c00313aa2ce4105881102ba165c2f689071206212c47588a5127606e4502959f0b7a2c940af8a05026e0c340cb8ae5080a064458d947702222b24154c2fd074a0d7a088c1af1022082c1cc8ef92d1a04440b380330c4e0f1a0c8c197032220442148433086a10dc21c952915920e64b4e8ef92d1a19d433881110dde543c234846f08ee48aa0dcc437087206e40c7818d164a11f457241b993aa082c59c881102ba165c2f6890302bf27540d7820b0bb6057c9518a8c82bf105c41a80c5019a59ca0aec9d51672000c21984390a82043c09b8a0502ba241442a815e835f10d421c8143028253120afca05035e082c0af81b8835f06240c793e91649057e50285eb0b3a49a4b2793e915ca062453383ef036d0576408820b0bb610d421b843913962c94b2793e90b1a2b9428a818903ee1fe43c68413161a156c27384e51636269459b81430e820b8c3798a8c80071c2c00189d51672082c408815d0a5e3d1c592815f0bda1664bfb8afe82bb000c59c881113aa082c3858a0502ba165c2f6815f920e24ec0af415da5462a340ae894102bf04441d08a3282bb20441058435086e10e448489cb164a4fa42c68515031207dc3fc8b0d2996156c0a18b1a8223204421a84390ece56ec3a194c480074a8c15484c10a5e04442f58437087219442c69269087210dc2c68111101a1c2c2ed800307ce05743f9882502be274c4e689a9136a27443c889cb07e6105c360890312261d043a187b91379057e41283e7087210dc2c6880d0bb6187430586190c26082c2f689030f1e0fcc0d78a5f041617b4483893b104a1fcc0af95bb0ed21d9c3a187b90cee2b123dcc435087254a41d2971715a9057e3f9838d0732057c3dc8a732e2e29ba3dcc7f3082e4a9c06180cd24de2b44b8b8ab68f1f28044f089f513fa1eb420b87912fe9057608889dd02221c2c00189b107ce20341f981af0f724dd40ae878f12f228340628417254d1e3e9ba815d041617b4483884b0f1e2a244c083a100ee05a23dcc0290c32086c21382a514860cf41ef478f882e082c2f6890712761c2c9ba815d254e030c06280cd1342264c1d087691ea219e44cf415d861a00a4219801b02be05747e98fef06a202e47948f8a8ca317ac3c793e924d226c4385878d0ca20f9c3fd87f10c3a182c30c861313ba06bc52f880d0e16082c2f68907127624c43b387b90742105c50649318e821d0c51f47bd886a10e450f952914291ee610585ed120e24ec21a84370ece0e340af8427254e07cc26a949c8f5b10d421c87410e8649b23c7c7fb0f1a1fe440685db086a10dc21c818903ee07e42ad84d50f1e16a44d48a0113c227cc4f8820b082e050c3a086f28f1f10d43fd843703f213543fc843903ee156c0f781890fe21e34385865107ce203421383a5291a187430586190c262774b6f949d1a2d044638580290c321e3c08892a306ae0d441a282a500065a3c1ee83df03de1fc4213478f901a17ac2ed8435086e10e42d4911b1352280423e93e90b1a082c4f6818903ee07e43fc878d0ff6104c26a855b13e2) (ReplayFast.packedGroup 6 0x149405d8afb05ca2c442cf8f190a624882292d3cf1646274c2198439016617444d08541021e14944a88b2c8a4b4a8c54480c50412177421b8439101a166c2f6910d242e483c292890d046615dc43187bc8a2b00a430c92a3054a463c88982ad2451140e9e7800304de033430e860b0e7a18643098437087228ec4d88a5f14a62024389921d242a15cc91196d10b8e174452b8a4708eb082cb88426f8c3a00b4014861907ce4a8c152826f14760fc41fd8a9513ca06746e8821307ba1fc43fe83072b820dd4a2f815d80460572137c0290c324a8c15283e70c3a00b401183f907ee0fb44ee8a43042606746e883dd0fe21ff418395c106ea517c0aec0e72a123bd2066c60b0036000c942861d0e7a10cc21c8569019a09bc1fc83f713ba04bc281851508ea15042e8815c84df00a430c92a3054a0f9c30e802d14760fc41fd8a9513ca06746e883dd0fe20c1c1d595c082bb0f9c305801b250a187401683ab060e3c5c32440cd819a16dca9040cd8b6e4a8c001861d0c161cf42b4801b250a145432a84750a620574305801b250a10dc21c939525764fecbcb87f91422289c2c6871301990576011861304de5e5c0ae46558a2a182c00d92850c3a00b40118613086a0eac0be826f060e5744508865188325e322dbc0030c3a182c39e856900364a140168433087204bc2a085d10a2a140c23a83ab060e16dc324caa709d62a622dbc60b00364a1421a95d088eb4a8c30e802d0046184c21a8e7104de0c1cbcb84748a07187430580030e7a04bc21984390a06150228ac60b0c261a22281c5d100524b9223ad5d1142105764ec8a2f144d033651189d90f22141a001c0030ad2057406680f3886a10dc26f84f901e62c320aec0cd02ba11d4281948b09be2872281c4f912f111d600185032fce209423a45038006182c30986890a060e341cb92a3272a5f9c3f9882527f613dc5624503886610d428181851ff9140e21984352ed10576066815d09ee27f426f84dda81e27c2260d3972f2d0576066880d0006081c2d485ed120e24ec0ae83e707f64a8c9ca82190762109c3f9882527f6282423a867d09ee5b5c562447589ee2cca0aec0030266158406684750b52203410385ed120622bc483893b272e13740ae8a2309822c8a26ec433087215042dc96e289832c3c3a0867d0ed60e341b0836505d20ffca408ad688eb16a440682070bda241c49d843708721c2c29793ab0f1a1e442c68b0f1646288c33e9486819b182c3098689019a2cac09ec4fb1336522c2708b06822310cc21a8ffc819b10cc21a8ffd0046006c17280868007000c088813d1656033423a44bfa81e137223ac02900360b9405d40cd8006044406689f9087b1744bfb42c1904a601a09ec6d7027906e621a84390e821d0c996413d8006044406689f9026e2cacb068b31165a2024b208433086a10e433b813d0ba23d1c2a0856f163e1c2ca9485dd0f2223cc3a18ac0827b2cac2768af48223033421a8437022204f4160924b0aba06e450089fd0cee10f42e189ef2e76136c4f8443d93fa10cc21b97f713de1a9cb99925e8373492c10e81e7086610e42db81370b8e15040dc97f703be1c2cb23843d032a1304353843308ea490c92086770b3e2c8a23ac435097e11d2260cafb15da536433b874111e512fe21b859f09462c8c33b925688eb497c230924c887b5fdc2db8433086a2c8457c859f14b61abca31925e85830334088813d004610cc00d84350553492c12fc0851ff9079e40588091665077e20292fc8373104c20b92a30caa29ca0cac5df0bba2c3a0c9c67711a9057e21a84391ff615cc7fc413d886a10dca07813d032625d44c985b70b8e50d42ae8997131e057c4ca41939046503cb8793dd13e2135c4f7413da81e187401680230c1600a430c8613003610d421b813d1352271c2ae85b70b8e50d44e489cd138a057e22484750b3e492209ec0e3281e008c2148433003610d421b8439010a157427195ff13e22c044b590e90b6e04dc03c8aeb1606167c802900b1ff63dc47f7847908ee1414281844b089a00ec21e9330822303340118433003610d421b843913aa2ce450285b7026e171c59285410e16157458d8111166e503cb879435161a26940428aff089201e423a8ff682231d0421a8437101e19dc3b1894111da5a6458684fb01e75cec4d240cd800606b40668b310222014c57f40cd800603cc09e89cf165a2bd40c9899b25462a0ca458b07019a1b140af4193818e057cb068b2b281e2c1c362960e82bf202410193352c8210d421b843902be2c7c2dc93e90b1a06240fb87f90f1a156cbaa8b1282bf202410193352c8210d421c85dd0f22063c0f6963d122e2b043a0932a818f031c0629604827b06b4014801b017e04462e197f680a7126cb7140038006014c079c49b284d000e079811100a616a440682070bda240c4578003086e10e409e92a302be29dc577847d159a51ec523415f8b52203410385ed120622bc0af8b2314fe064c087819515ae51ec52941958b52203410385ed120e24ec452884b032a2af46a08ef92d1a09ec511419587fe0aa20c9c5a9101a081c2f68907109610d421c819302ce14940a08ae083270e84511419187e64e3a0afc5a9101a081c2f6890510aa10cc21a8437087211f42dc854127d21634087818903de07dc3fc87f10376156c1f383f315aa)) (q (ReplayFast.packedGroup 6 0x57e0018821254600a430c879d0806109c0f782a507c5014e40781928007014c0b489a100062c2ca0784fb1665000e02981691342000c2738b2c8007014c0b489a102c2274c00194891646008c00d8435086e17142ae8b17010a01e4224815f1fed05a602981b902d22cb20dcd43d000505a60298003086a10dcb9d8b0b09b24ffc57d416180a615a40b08b2c818f173c2a0405382d210d402984370872233c292800280a7014c00193ff15da014c0dc8b1502d213c406341b982d2031c029800327fe503c57684d9160105a602980030aba05a49e2940f132a138c5804169800615a492593c3004610cc00d8435043a097a063c053000610d421c81b9162654a42b08ac1139e0e6406382e525a62cacb0681e713f205a442789410ed619e451341698ac2273c1018435087254a45608141086605a4037826e83cf2b04a448b1f0bba59040dc861d005a079c55383070d1a2b6c3ca82eb0fde22acb4e40c78ac2273c21a84392a522b041cc814129122c7c4cd8209018e211c6ea40c79336031c2ee9641114620d421495ed032e0ba43468ada80a7014c2b485770b6e266c0018569097e13ec59544bfa7fe12fc57a45b78aee000c27c84eb27fe263a2bbc00300a615a421a84372e7614969ff972e8a2b20649e345059022272a26ec8dd125a5e3a214c9f92c82266c0c780c71069014e029854300061ce4206856f055317143ec4257a7465f4a029c0530006095c55382918b8a51fa12bc435086e0a444c2973b1536136412b429189e6095e9ff8a9883cf174c21984390e7243ba029c00327fe014c0f389cf005a008c014801b138a13cc26c89712916271a0f3c1e7277e000a0f3c0530006079c186802d0866006c21c813b135215043858257139e5b8c0118433003610d4a0b90e9055109be9258ffc84af44744e6830d1022272c483893b2b7614944d641e780a6000c30e860b0c32184c2e985c50b7626a44e789cd10225b7c1fa946c82bb0e7c425893b02ce0ccc3b34053861a000c30e802d00a6084c2e9840f03ce075c7a9819d0612103c94792a3285205720f3c00300a6103c2e992bc82bb4e54ab8405382860e7c1868741000600b400d813b00a6079c12b820302ba27e212bc741073e050c186801b005a04ec0f384330872059c4238849109e23a442a89412d2e095c2a0870b08ca1da212bc61d0c16186430985970b8a295c4fc81eb87ea5a4a0f3c4330872204410594dd02ce1c2c4258541120e165cbe940538006044c0ae89f90226079c029897483cf1eac0f382e513f9079e219843709e227bcacf84b682bb00a400d8f5b282e02fa029c11309fa139c26e89fc8007014c0018a6681e71004a97400383ce00a430c92a3054a014c305801b00064a145578b3901e627541cf861d0e7a10dc21c8a33076e08cc0ae90e321b6436420c90d507d20ccc572902108fa14c4592857321b9057655780290c324a8c1528a8d0c16006c94289d5005a0a3457281eb02761004109819d1ba20f743fe837502b907ae21c843725462a341468ae508fa2c9421a95291636177c5198233272a06bc219854103d6095c0898a050802084c0ce826f0a2a0abc899426fa5460ccc190850f06ea39840aec15d0401095e20b8437087240b480f902f0aee0aec6b641eb8416080c59885c71409079e014861925460a940298a8d0c16006c0019285155e2ce407989d5073e25b430e873d085210d421b8439272a28cc119910521f6434c87e90c50e2a1c3c1468291051e095c12c825515ca219c564847d2a522c9458d85730a0a43fc0088531022a4092079c0530ad203cc5984161886a10dc27c84df13425cec58540cd88324232029c00304de033430e860b0e7a00b430c84330c26006c21c81eb027615040298a3b1362297c4ee97390406044c52b89550b66294a029c4330c3a182c001873d0872006c066802d03d604ec2a0826f02c20e3402996e30b86079c59685c92cce28020f3c4330c3a182c001873d0872006c066802d03d604ec2a0826f2dc6170c2dc81e713ca2a8caa88aa683cf07ac014801b0c16000c942826f02c202dc066802d0276187439e841905ca19c478c40538866187430580030e7a10e400d80cd005a07ac09d85410052008c4e989b913525b9c4e785c300a627120b0c4330c3a182c001873d0872006c066802d03d604ec2a0859704de4a1421b8161082211f42db867103ce274c4dc8713240242fc194913283cf1874305873d0caa079a338c4330c3a182c001873d0872006c066802d0276150435486af15f2170c45346558caa2aac4f28203273119561cf961883cf079c2e48a0116462ccc10181130f22063c324c6a90f7d16de0f58029003610f2292c50313a60e744dc450387360e842e4416183d600a400d8161087b0b9405b4161a67a10cc30e860b00061cf421c801b019a00b40f5813b0a8209bc94288a70d52476478c908b2dc626e44f281610b724e620f5c0290c324a8c152800304de182c00d92850c3a1cf401693cf042610f42818427267a201c3f888251ba20c249358a3b14d62a8c54a8aa715560a342cd86c10d5207aa281c60b0006187439e8502887b0e3420c843c8a0710cc21c81d5222d10f600185030a4a10f41378433086e2a643579209093a484a292c5030c16006c001928504de00a49e780cd0c3a1cf428a87131646) (q (ReplayFast.packedGroup 6 0x1cc0d6841108f308bc114813306c1101e385822f04522a1c3898a6901f226cc09983b106c103e607c85a90b562a044a88a7481f3282c1018a8700e629c4117822904560e8423c80f914da39cc1d28a7b06c2050cba940f980e629c4543820301f211e41d08407286111e60c6940b109111de10193c10321101e114860d0456185403b897f083243340bcc2e50d0903e61d08203101201cc538822f04520d741b183a5021e29b40c8843910ad01ce4b3822f045208ac116802d01e629f44ef85dd031e05e420383ff15160f741ef85a30f2207bc0fb87f90fe20e2c2138a6d071a0ecc1d88415150e26cc50588090e86080c0a084770e161c343888363021e11e40dd885710a6212c45288f1106a244c0b2969d1a8224f49d780930d2a01cc07c951c88f305e4117822d01e6277c2038479151511de117822d01e6277c0bc83ff07ba07bc1ef87f1084e0ec44d9840715160ecc543802d14fa11dc23cc3fb146911de101880905db1e442d1818f1af505e6117822d01e6277c30f860d14d2141c9c583dd07be2a2c0f781f903f61fc41fc84270c1605e423b873d05da0ed408989b288ef08bc1148e4b22250bb6117822d01e6141c9c583dd03de07e40fd83df0fe2109c0bc8a8b0c1608ac0fb87f9071629b44ef8a6907f200b453e85a32cd60bb454041799516182c4ef8a6907f2187c114860d04560064b0f81791bb21cf450582efa2b2444c1398fe885db29a44b3822f0452009c1159087211a4174813903f0b86396429c82ef05da29d4841907f08ee11e4505803d0c6e5472305c9df14d20fe4117802b045200643898a87076a26cc09d81131c9e409a283ca69045e08b407989df005a29f40c783e708062a2c2d185071366080ca26811312aa217454385670c162a02283ca690a0e15a4540450788062a2c28387130ad62a1a283c403151608bc11680f313be00b453e879107ce141a305c02d14fa1674103890d03cd00b60d4802c880f08bc1168407271516de3e187dd0f8115de1d298068a4b1fe43f983ff25d20f82260c4012aa512fe408961288731d0c0a0884b114a24ec0b3969d0ece043ca394437881e4ca221ac54f17a510ce1f083dd08531a7cab743e5b016566cb4b41d38ee21dec402416983a60274a02413d808a021a088c0030f421e94c14402d845e08b43d383e48053055c3ac96608037006c7ed8469240d006e23184611fc9000e0018567003613dc09e402388d2477200dc0290046006c08880ed00590446043802d805a000c21984351ffa1e242604029800615ac0148111087210a425f80230c2609b41718525086e10d498781688a4b00b42198435228e118c8a2443980061e242198435245d10de03e89b504aa26f20b4c0030abe53ca088c4370aee26b2014c003005205a43c4801b00460224088443780fa01e44bc402982d200a4214ca2b13a200b4011860b0866184c00d843501121a1c03e826f1f9500a60b48029000610a412f93951eae4dd421a84392a5210dc292807d0aef01ec4b84429a6ea10d421c9529005a187430586190c2607f47a884370aee27244b889c700f610a22bbc07d0a4b00b4219843509833f2c22f8fcc886f4dd40168435135a25e4a798436805305a40148435261e00b4011801b1362293c5048a4b011201f42144029886a10e4a9481690036008c0449397261e00b4014861905c60a949ca81af086612fc231932729e512fe0168433086a11b48ee443780f23f32214c4491f9909be7e684611fa906e6231846f23d506bebb88fd682bf030c26a402d82be4a8c016838d0046182c309801b272a1a1c0b48089098226b20b4c56b0005057e001802d0eba0b940af958112e215b40b4415f800615ac0af4169a81e09bcb97415f805a503c27189c6805b06bc0af838d00061874016861303720c240b4874f25465bea0dcc4bf037213dc21b41b983720e3421444bf83720e3425f84298c16184c1728687085112fe0dc82e526ba28aa21bcac1072a289a214c0030e9e184c95188210436109c3c583432df506e600188210052006c1c681b9017609be0148433003610dcb2584b6837300a400d95c1016d06be2b38002832b11bc8cf41938b9e23d20afc38d00064a8c4108193084e086c0d7819502be25e40628a0c832b000c410842703e24e5412f415f835e0e34951815f000620840b08193087210dc23e933d032a52340dc8141144e10e421b847d1466544c51141af871a4a8c0af8003104205840c98439086e11f499e8195084e086c0f8839b072a4e540d7841704be262406281b983722b0212fc74f071106e60018ac9157a544c2af8143157106be537889114d506560018821084e086c99e89f909f225d20c9c38d000620840b083ff032627941cd89d8832710e421b847d086a4a8c1c6815f000620840b083ff02d254a40ca83e70406064c1cd81130372288c0c7825f035e2a344d28417018a20d442981b684bf080c001818f0b4651344298855120a079c12f85672669097e00185670851079e40685ec83730b945198a23145628242d18791031e202c3244193840610e421b847d086a54a40ca80030e9e0ffc0af88212546184c5578aa314d654e451d8a9f0b46063c0a18193130a0b949ca96fb07120f340ff96f53055064e0629401302905a60b48a91073628520b4c395072228420b0c4012b81) (ReplayFast.packedGroup 6 0xeb4342450f944a009c00c850f1652209405b8073045e08a4115822d01e62b64146913721aa09541198abf0aee2a92287c07305724b6223bc21926cd101e4d5938514250dbe114822b0ca25e5a1b5c22f0452572a17bc3f307f62902149c22f04520ecc14942f585ea0bdc52083f513d50bde1f483eb13b50bd651c8a9307de278a11bc23714722a4c1f88aac846f08dc1f683f7148108de53183e915c5064681a831321e105961e0836b06da4cba039c073046e0b8c0c8816505ea266426f899085eb01cc0c8816509f2138c58240e580ee039214ac8170dc90a4e39a835c846f08dc14a819100e6059417a829313310bd60c8807302ca13f42748b04852b01cc11b819102ca267458484e716510a4e2728990846f0b7c03941bb80f601f44b74191904e50dc03981912db20594171976701da4efc0dd8237052629643578b3485271aac3538a62846f08a4306822b0c2a5e9c8a787890d0906ee51484db14350646039816515d2064417184e115ed0646039898d02ca138c574416581be1b4c47c40f9a446443418f91b480e728d4505850f13660dbc5368141037605940398a7112ce08ac1ca80f90322192432a8a69081a603454589df046e1cd430c97b1021e187423b423782ca08a439a9104832303e40dd83b3080e29a207cc50f136606ec0108229003203e40c8861305ca07844bf419181f2143c0dd8021045608b400c8237226e09cc7d48191010508de11a823712ce01cc53881bb06de29b407c829505260ab433886c305ee0bd4a8e46c3845e46e2338c50f136606ec010822b003206444bf808300ee3e6232ac22f045208ac11690f5235245dc338914281f319541b78a6d01f20d3420e86c28cab0dbc536850f00e629c453483b70c9103e628789b3037610342058a8b01f2277a1b7ca350caa0e945348a0b046619541d28a69075a06ec20c819106dd195628789b3045e08ac7398a7b028606ec0398a712a660e141c18a870e7e1fcc3ff81f103fa109c32a8a8b251e10344ef8a69031a0e7cb4d46558a1e26cc5438143037605940398a710f26202432a8a850de61bc451a46f38a1e26cc2ef807314e2104c4a7894911d6244cb4b86bf088e134c53c46558a1e26cc0b282e512fe282c104807707424ae2287c22f0456143c7848a6c8a1f009c00c850f076a1954534812d016e1954534935f1516143c1da812d146a08a4013822b05ca282c54286a92bf6453a378c80b0d521eea32ac50f076a01cc32a8a708a1f143c10c86c3141504b61178229025a102c1ad46c3950e08a411683970d862a144a68679220246048fe82ad14691b0e0398a71004e006441282e5084e28d43248a690d2b102c05b4671852a0a4c17b82f5046e08d4a8e464985d61922287c1bb00e629c41178229076229a450582eb146a08cc28741bb80e629c40dd8671074a29b41d98a870e86282c1d889b3071a05940398a71045208ac116869505ca2a144a6880f0cf21d9449c88a32d3a0eecbbf80ed1f691a5634a8a8b0ce20e9453683b1136605041d98a870e86282c1c6816512fe082403b967b15025554b6c469580e629c41f88a348ce30f9c0398a71045e08a43388a6906ba0d6c39c8a8b07e61a52338c07314e20fac1f689df251e2a2a0ddc1bb14d105960b283e70e1601cc538822f045219c45348363146a0fbc34ac13713bd19d67bd82b11f6d19c60b2807314e206ee1f48a3482cb06ec534816515161c4c5438671080e28d2338c1bb14d205945458713150e01cc538822f045654cc536865585d628d45058649845e08a41c7823321c9101e505823300e629c41178229075a29b4175850e82cb06ec534816513be01cc538822f0452103c5058407032228d46cb823314da0bac873440782ca277c947840f037629a4117802104560064505836f063e393c89f82731e3a3ef21b7ca0b12fe01cc538822f004208a400c90e705d629b41d589b303c3020c03b8f80837705944ef870b045e08a4205813706c506465058229045607820b2c70b045e08a41158191151606ec1b789b3080e29a4206835d06c60e341d2810f141629b40a0816503c30b944a680ed2f19059650589b3040625fc03b81651092213442a883b03c1184e5058a8704522a14305c94d0cf2443a283c1ad087b009c00c80b6880f0dbc4d981bb150e06b4015822900320c341cf81130276101c21e8419204d10f611784191c9d101e117822920b60c7c812436f83762a1c0c88a8b00e629c4117822904564d7c534836f270a29b451a839305d643941198a0a86df0644545935f14d201cc53883ab14da282c175836f046628d21b7c22f0452143a0ddc19115161c2c1178229080e29a40dd83350642044c19690e5076a26ca0ddc70b03222a2c203807314e206b401580190ace2a040dd85970b3a29f43cd88f50ad626cc09d84190c3106ee0c88a8b0ace2a04103870b080e01cc538818d037615ac42988af10ae2294534807314e206340d6802b003226cc09d8619071a0eb4536814105d61f941b74407845e08a41d9840d06b906460d6807314e2009c00c84070a0e26cc101860b021e28d430e819110b6254c309843d150918762d485671501182e0d6870b00e629c430c83b30832182a30cc22f045208aca99836114da29a41c882eb0226416a283c4070f561c2c283461390164bba283c3b51bb2)))) (q (q (ReplayFast.packedGroup 6 0x8a411691710f5a4352015c02b037610f4a0b976681d701cc115822d04aa01dc7c9402b805603ac52a81650bb6276c103822f045a06ec9c58a41031a01cc20b822905ea0eec1de935f052626bc52e881103c20e341d28a3d0e8610e472482bf122907860dd822f04521c320b2c0eb14aa176c4ed8207045e08b40dd938b148206340158073082e08a411582c3218e439c15e82bb03c229644098165147a1c54503860b14b90786114822b218e008400c8237147a0b94387897b140e07844d74237846e01ca161c0eb14aa276c10381bb045610f416182c522a6173cbb342c58376165c2ce876314a10b0e03982c3045e08ac7398a4d05ca2964409870f0e2a281c4d78a5d04e209cc13a92be858708dc51e40fd81fa01ca075c02b045e08b40dd938b00e6009c00c828d15b203ac16182ad016e08bc11681bb27161eea161c0eb00e60a340138019016e0b94117822d03764e2c56e822b0452431c0398a1704aa2ac438a860b15bd03ae117822d03764e2c039828d004e006417a82ab05262b7c40880b7045e08b40dd938b05262b7c03997b305ca285c1c683a515ba19e4c168ab0805700ac0dd8073045e08ac16282e514aa281c4bd80c501d6225416382c30fc21af412a8a3d1ce61c3c38a8295149a26bc52e866b06b103ae50382e512f61e5403980c513b6081c0754795845e08b40dd938b0c3e183430d86150ca201dc17a935f2dbd0b1601582c5140d1d8e3cd9328858b00ac117822d03764e2c03982b904560b9c52c821b0d824d9c16282f5226e186412a8a3c858b0e340dd807326be0a4c1d289af14ba0b1451e402b845e08b40dd938b0ec62b640138019016e08bc11681bb271601cc172821b15ba4d9c4098a1700560bd49af8293074a26fc56f895b156100ae039822b045a44dc12a802a8c9308b43244763845a08ac3b183ef226e10f40dd807305ca086c9b3802b04aa1e54512402b845a08a486a822b226e183430a802b0466186413a87b9951e462c1498684805708b411490d5045e45c4015801914261c3c1d28a0f02761eb618e90488f2b08b41f7822b226e01cc12a84f714511d8e21e822f045a06ec9c5807305ca27ec360876305ea4d7c14997b3074a269c4ff838d13ae279c162c25502821d0c162476380e60b94115822d226e275c12a861913cd1c3639c835c8c9319440768fa88bbf14cc7f4436f841e5fc21b6c80b0ec50bde37a94b52a3d08de12a8a06837701cc117802b045608b400c81bb05ca1e5417b836d140e298c12a880b046e03cc1ef89db0f1a1fc41b5836f1472056c1fc8113027640fa11bc79503760db4531880b00e60bdc503825505ca08bc1158a410f260dac11b8a3905d644fa1b5c073140e0954360841704560a4c1b5894d14ba26bc33c87431a823a44a21436d85ee1e540dd8073045208ac116836d0e1a1aa43dd864904aa177a386c36d05ee01cc114822b045a28c45718255051a44dc378d13b056243021b6c2f70f2a01cc114822b045a0db451882550f5a01cc17b81bb05ca1e541b68a3104aa08bc11680f3140608a411583f5155a03b414986f3129a5e9c157977e86db08bc11683df0f1a03cc016836700e61b04114822b10161aa41b686f10bbf433c155913a86db01cc20b822f04563bbc8ab91b904aa0db451089d71226168c4a4944a85ef01cc3ca86c1045e08a4115822d05ee00b407987b91576279c5098ac7147a168c1fd880b0d52455c88882750ec50bde3ca81bb05ee2b1c51e870d0d521eea17bc0730f2a1b0420b822f045639cc38782f7140e298c4d78a41149a202c3c985df0e2a29743a08915127619e41d0980a8e2b08bc11587148c3308a4306822b0c2a08b489b90d504ea09c48c5861322ed0bde0dd82e500e608a4115822d05ee28c4571828d0f7a186489b47bd85ee2b8c1178229046e0fbc1d2835b026e280a17bc1bb0f2a08bc11486a90f7608dc17b83f1074a0d6c09b89ea8f7701cc114822b045a455c888918d01da0a347f38273142d1e560dd82e500e608a41168a29166a29643ca825515861ee456e828d07e2186686a865104e203b430c47b9845e08ac11683df07ba1fe4b4f4795845e08a4115822d0f2a2b7407989fb07f61eb689b90c7055a455a3cac073045608b414683f1226d1e3e1f8828d23191dee0f884268ecf09545614763924a512a38ac3ad2a651c46114822d1f523e041568fe68e1f08bc1158f088e1b2b1c1f88ab08de708a4115822d1ef20aac7c946f180e619241fd825513cd1b0e1178027045a0064338c0f3016d19561468a168ca308a4115822d226e09cc86a461d80e608a41158a93156208cc12a90c68a1f08ac11682ab056209cc89d436f80e6187c11782290c1a186c115861514c65b7c10c8dd906d6109c52e873d14720eac3898a3d04aa45048ac831721a106ee32a86710376194427c850e8377006401080870c1a18544bb81bb1bb20dac344861d06dd19c6328850f0caa006401386c30ce202da361c4f912f519c6117822d01e6006401080870ce213e44c5467180e608b41f8828d1f511956328850f09f2268a328c027003202dc03982b905ce50d4b6c4649845e08b450383fb07e2285c07989d68c3b08bc116898307da0fe44c580f312e5143e597850f14aa08bc11683fb07e22b6407989f68a1f143c52a46198c1a18541b78fc90c27) (q (ReplayFast.packedGroup 6 0x44d413e80ed0bb5143e096822d04e609c40768fa6825b03ac1de8027003204b405b40eb877a08bc013822b045a00642ab93850c16143c2ee8671152608cc07545dd804200641dc80eb010e1772287c0730042006454782330d862ac414680870a1d18660398229045609541c790c48c1708ac2ab822905ca10e407697968873183430a868681d701cc12a8229045608b486290c1071e03aa1dec3bd0872155c039802b004208a401380190106177405b80e50802143c14680eb131626fc571807707364f2a287c229045608b404690c0877b10e42ab83bd045e1834115861501da0b94342953300e608a411585dd229e182c12a850f2189182e0158073045208b45478ac313761aa41cd8ac721a6100c1468ab08b9b03d4377950e811b08a411690d304ee023221cc5cd0056102c20c840d07fe182c1de8073045e08a4306822b0c2a453c21e82e50d0a54cc21c825515861aa4563443980e608a4115822d218a430414684388c1700ac01080190c16020c20c85dc8c170ef407685dd0c1a18543c486888bbb08a4115822d229e0ab42ed827304fa5e522edc22b045a3e9c1388f928b9b008400c80888aaf1064015450f872a0e3c4db43bd805610641de44c9aefe5e447bd43bd804208a41158019077910e65588395137d0dae114822b045a0daa1dec0892f2d0dae860827921bd0d661f38f1685eb208479c42f3901e5fca178c79b2ebd07b60f68fa0825b0ec409642c5807a538a161c0dd1c490afe0838dde857b0eac73842bb9042132214cc09d0ded0a5e04d944e81af000c15c807301ad0a4e2dc941a84b35e1c46b423b87f2599a11cc225110907b613e97a283c3080c96541bb873237520b2c62f0d6103ae0398a93051a28e2072c40f005701cc0108229045608b400c81bb005603940f08165102e03ac146913721aa07b4324865104aa08cc38882bd010507b601581bb277e289427c81ed058a25da0f6c4f9143213644bb8165005606ec2ab8a1a81d706ec0b2802b03da155c4bd93bf14aa03ac2798a4483db06ec01580eb148a292426c93bf14a903ae0b282c512f613e4075416583c20394039822f045608b40f6816504720a3489b917104aa0bac5078293129a28b433b918a847305940f681e101ca01cc117822b045a281c12a9137227e0f041758a3905260dac4078a5c82cb07b40dd802b251e0e3440d81e101ca01cc117822904560aec7398d970e1e15dc4a68165051a0a6414b8a0712ca293452e89af1472203c33c9155221e46dc1f28259047608e417982f10e49059601581bb10360aec2bb822f01ca08a4116917121aa18645078165063e14dc8c742bb83c2039403982290c1a08ac30a822d147a284c146913721aa09d411987b883db07840728073045608b452c8a29051a44dc30c876683c307b40f080fc83db08bc11681bb271629040f0898b01ca008400c8a1703da020c4df80770e2107b6117822d03764e2c0158a17102e290407297e70e1e18720f0c02b016608bc11681bb2716078456e8acb01ca290435587ba83c308bc11681bb271600ac2e6855705e9039600180e5005602cc15f81bb277e08bc116938b00e6187c114860d004e186c115861505ca206c0f692e526220a341f4876f03c25c141498237129a335c15d977f05861bca17acad9159e136456542c5816600aa161c1bb10360afc015822f045a4e2c0398add14520fa412a8aa90aee2b0a15fc2c3057e2912161c02b03764efc52a80e509e2136452c855714910afe01580b301c90aeebe58af309ca2ba211bc0d5253d07b656e8acb09e22b620f0caa9154a13c454b40eb805650d452a40e581ca06ec07e8817005601cc0108229045608b400c80eb12ee25ec14683e913065f9c2bb8083130e0954860850f0de503ae0dd802b251e0e3407e8817262203940398417045203140758a0714420a341f485dd032e283cbf38577052626ac5098a2d041205040f6885f112a0b1c3f0843881d700ac0dd80fd102e4c4494780e500e608a4115822d01d6078412a8237051a1bc211bc07304aa08bc114822b14ba29442ee8197046e5f9c51c82eb21860cbc097903a846f01cc0628417004200640418237135d078603980c5071a105c117822b0576294451e85dd032e39cc3878a4d03c226ba15dc3e905760af6bf3870f151d0aee1f48073051a0084114822d0032020c15d8577137601dc33a42bb80e603141c68417045e08ac1db8aa1136e39cc2ee8197041201dc54e8143277503ae01580e5004200646ec82931b2e020c0758a3d07d22a3a075c073045e08ac12a80eb147226bc17580771f2903ae039828d07d203ac4db40e5805608bc11681bb271601cc0108229045600644c580e515be0aec1498d971482285c4df808315262ac4119807704aa3de2072c22f045a06ec9c580e5137e0aee0dd80fd102e00ac117822d271601cc114822b2fce1c3c5208a1715262ac412a823321820abc86740e5805608bc11681bb2716039440893bf15b10396117822d03764e2c4c580fd05760394558415d871a4a3a072c22f045a06ec9c5822b1ce62b4c3a08143102e00ac0728577152503961048073018a08bc11681bb2716057441c80e5142d0aee0ad822f045a06ec9c5898b00e6008400c8a17010601dc12a86f3148108de1048e49077603aa0f0c143041201dc9dd4165845e) (ReplayFast.packedGroup 6 0x221445381ad1a56217c2ba810f0b2e1ff43cb88950bc6306445583f50bce178c6d481430bca36bc0c793b29157178c1cd8cda910b229c0d68884914f229c2f1849f115634ac2ba843718ba36e409b8d5d07ee074477844378b2e1ff421b48ab8aea043c24f85970ffa1fdc2f385e50bd222ac458881309ca366c6ce8c150b36082c6d2840f251e1f5447a838d0e16537c6d148b1893e178c2f293550aea165c3fe87f7081e14dc3ea48ab825e15d2453c49f0bc61794424884d18ed22461198cda90bf127c2f185e50bb236e46d785a318ed17663988c7d0b3631d22bac49f0b2e1ff43fb85e30bca17a498f85751c8217643e8885f112236ba42fc5750ffa1fdc2cb85d90fa217942f4931f1c82127c442885f1b6222462b99582910b127c2f288ce90bf1ff43fb85970fae1f44ad28e2d1ca2127c2f4840910be1394693485f8bca17a498f8e41093e0ab4718809b05424b941658dff1c5e09cc2908e430ae633622ecc575110a39422bac5e5093e165c2f181fb0aea55ec2ec885f18ba36e46d785a318ee22447978d5c91233b0c1868891063a50ec73c485f8bc6179424f85970aea176442f935491233b0c1908f5c90bf179424f85e91122166c42f48918bd22242398c59d0b5236ca35fc43d1ac517663fe87f70a421f422bac5e50bd24c7c24f85970ffa1fdc2f185e70bb21cc44538df91e6222143e887d72b4a1ce439783e71cd622ac6d48d2b1b3e36bc6da8db71aba0ab42ba880f0d7e1d0418e8ea512ae3ae445883c92612364a455c5e5093e22ac467c84d109122ae45385e50bd24c7c3fe85971e6210dc44248a78e62127c2f185e50bd215cc6d88daf10bf13946ce4731893e165c3fe87f70bc617a47a088850fa21f5cad28e6f0e721cc442f8d5c8e63178c39885e30bd208cc66b4895893e178c2f29588910b127c2f185e50bd231749aa88850d5222462728da4910b34a42cd8d3090ef3d1419a8e6e90cf218c72a8e2d063e38ca431d5b31d8a0c7473e485f9abe13946ac485d8cf2336a426c4e518f216746d84849893e178c2f285e91b3a367c2ce8c70907706d477348398026540a40cc6270c5639f2403c6ed0dde3bfcabd8eb4893f558c256849f1e611dee2e7872f26f91d1e2bf8f0083d30d340f4454b8e8e152a292c3a50a4a5c5c1c387f10ef51f9e410877b11bd1c9e399872701c91f960e692b48f871bbc31687b30d261c7c496929911323a1a3e0c0d901ba15923dfc0ff1d551ef631984af0f62562c21f46558c721e04ad54507896658821f0c1a90f4e554c1f08e5325fe11f221ecd5b1aba167c6b9440798ca168c6b94019805a006207ec2c70fce5072039d47b1aea391a00cc019141e00ac283840b13ad006600c838d005a08bc1158073073e0e445169533142501ce00c802d071a26ac20383930ad628b2013c45b1ff9006621e802d01fa00640158073104a10640b08a070caa009a30fc33520b516fe3cd85be880f08bc1158406804f08bc114822d22de434c18f91848033006401680270ace289200cc30d0c3e183400c873c804f13e44bb40198056009c00c95788f771cec94694ba8f73209c9ef47ad80d2576a3cfc72f102a0bc23cbc81b2ad11e5624b869d0fad1dbe129936f0cbe04823b3d1130642439a3b1c2131036103c0cf927d0b824e4a392c0dd005d1c8e2e787d88e2b02a405781788e2316f40cf836e8e1f594c95298228e1b13a4b2e40098c76012c258844480030004004811c8def03dc28646f38c2a197c32e806d005d1bc63cd87d28d870264b8c46a58ffe1fd43c546958cc26002149c19f016a0a4a001c0030e45078e00181e28ceb000c3cf467180061a920d1c00303451946001931c8c93000ca19462180065f6a30ec0032821186600198288c17000cbd445dd80065d2a2edc0032df1049600181248adb000cae4408180060202067c003019d0bfe00182fe8acb000ca2a41478006051a2abc0031985143e0019386877b000c99b43a980061e5a1b5c003250105e6001927e81d7000c941402f800600ba072c0030c410236196892110824d2a016c60b005a00ac205843c8107120c11b402d8106023451c838f01ca00ac117822b045a106430c913d063a0bac18f903d1482454401680f3080629444ed8a630a7a168c8a5408381ca023411780210456006451e80eb1472155c9c29533135e0e6c1d482e512f6020c1de40eb811a08ac51e80e50056008400c836b01d605e452e83a107520b944bd808308320ef603b8f968753023452e80e5005608ac52c894d0cf210648a6436b8c3e183430d8615147a03acb6f4179845e08ac1d49532825b41e413a902481cb01cc12a808d005628f40bc84190056023451c822b045e187c01082290c1a009c00c93852a6626bc096808312f602dcb0b807701ca1cf40ec4179811a00ac115822f00e6095451e80270032155ca998695025b08a4306822b0c2a03b40bc979681d708bc11583a727090236015841900e608a4115808d051a04b407580ed229e0b9401583ff081a2b743548ae2811b01cc0468255045208ac116850f218102361de822f04564e1409680eb0452183430a822d0bba176c860808d21a60dac34486870ada2afc26f8ab5261e1594a5e45db8056176c03945dd877a08bc115938501d600ac039850f0bb70a341ff8ab08a1f04b4115822d0a1e))) (q (ReplayFast.packedGroup 6 0x166c689413d830a178c2f387890add003e1628549001e1fa4792400f8a92003c162813d10321fa429a8e3e8017120400586f890331fa477b413d8a920b1409e87b10fd23c8209ec437093604f431a96911186248421d8549058a165c32b88191092150240cd57b0fd23ada32bc635063e5e4a2a4c13d001e0b1421b849b0b2e10b4381881910c618d44248e3d1c5e1504b4886570a0255ec2a486ef1c65219677d85471d45152631a8221117e230c48789210e3e0c7c4aa86910d2615242a38e9890c70b140078e551093178c2f3878902fa15ba40cc597103210646f44819827a003c38187170c6e10dc24d803d25c222fc21682210b2e1ec474a8e510cae148c7a086ed2b0e12da38bcf0f0f623c2a381c7030a6a3942381c7f70ffa165c3e885e70bca17a429a851f1caa1ec438b87031bb91c5e7218573092755fc720425b8892373a09ec00f058a217c1c68e7d1cae39e4716862d127a088c09e825b1cd6124c217890f125a1c5c3ae85e30bce21242b7425b9cfa39e43d8893d0c5a10dc24d85471cb6096cabb8e6884b710b432b936908323982007c2c510be10dc24d800f1cfa395c73c862d044604f440c825b1cd655dc734842d0cae219446292cf0962399212dce7d1032088c73c849304b5206637686ef124a39ba249c6570fd239a212dc42f027a39f43168865121e2394496950d12ba39bcabd8862827b1a443498e6b0a8e396a007c00f0c6218d47ae400f858a003c09e41b381da4fb209ec5e30bce1e242b787e9030a3c942338e2a801f043c16285970bc6179c19a800f0a0203dc37685410f1215bc0ad95a1107e210c46e89332a1a2574abf8f30801f0cd401c800f1d1a3a54abd8e810dde257449a887125ee1064742400f866a00e408782c510be10dc24d85970bc6179c2f2800f0a82124c3c4856f04e6384c0ad81850a3638440788890801f0cd401c87f70ffa165c3e882c5086e126c40c827311e61ec4007895d0e4217fc37386ef0eba607c34586d70d62247c438824525ee0ab409e8ee71d7658dc753413d8bce1794abd851b1c0e007c076813c801f1ec41398335071a10dc24d892d126624bc421891b04b6003c2ff86b10dae5522007c7e9086e1104110849b0366003c25885490d22243c35886472a8915262f385e512ad06ce01c82210bce17942f4811f2b4206b40d9815b0a9223f44a48657121e1a3c348849912af3ae4aad8f26929357ec70a48fd811e58fc41480591c29096e19a8039126a21c412282ad1266210c49688990f6209cc11080f50dde580408f95a104ba096c0d985491052023c47e45498bce10b42a48b1891fb17942f4890f0c961a3c34884991d49206619a8039048621b44358921123620643d888f38a3e3d0240cc43709361c7c39085ff0dde1d744aa86b10dae1a2a162c85f086e200c3fb80571d2620644a48275058a043c01c849309621b9447980570bc617a4aee80ed08e238aa479c437007209d424d8335048621a4436886b11ba248448d88f311fa17fc37689550f623b024aac5e70bca3b0caad8f4091fb2574798851f2a1a3d02479c03904ea0cd4121886d1242178c2f388cb0dde056cabe871c892710dc24d85970a8255ec433894f04863c3c7858eb510da1ec4377882e858b015c749894904ea217c40c82c509261064779449390be015c40c8e93129209d41628579008e106477884930a6a3b82249c7b1086e126cb48803d129e231c461830d063e21c447e8eb102fa148c12093a51dce0ab40d68e9f0b5e151c24942c58af20f9c2cb88f30a6a0b1211fc331047d0b1621b849b12aa3c3c7ae96910562231c43882c492ab10dc24d8331129e3c2c11fc2b1047e21b4435892112361c7c2ff9338929f5a44a0a95369293217c498493d8dce1bb46fd8e6e926339f402b84370b2e200c3fe87f70bc617942f487d10dca39e4aee87b10db602cc64b4925aaf6397248bc321300924565ab8b510b362d4a486c6410dfa525c18348f98cee19ec62448f38f6a37a2453c62900764b82448d2cf0076561242fc5e30bce09241d983b10add213628d80252bc515d6a9b8637282a5a4224fc46f00ad124e2b98ee4886f15d421b85e3093e124c6ae85972ad515d621b85e3093e124c6ae859703f623a442f4493861a15d4a1d85e50bce124caad85e3093e10dc6d78d2b0bd24c7c44845758bca179c249955b0bc6127c21b8daf0b2e1ff43fb85e90fa236e498f8bc30f623cd42b98f4489270c342f285970bd2229c2498575263e21322bac24f0a82508431e94d28927229c18685750926213440187f7268e0942453c521061a23cca1d85e30bca127c21b8daf1a5617a498f8bc3114e0ac447c85731dce3aec0e8831d1c8523e67728eb903a20c7472048f3861a50ec2f285e911f24c7c47948f9a9fa56b2479c5e30bca127c21b8daf1a56224644888a79cd615cc737484d8bc6179424f84371b5e21344338523114e15cc79a831f1d71229e7a2831f1d75213673585731cde55ec2918866909321347164437909217a421b88a70b365b32453c5e5093e17a445348e9826e3cba467cba30b362e6a458c0ed115700fca818086914f137c6ce489599c2166c66c485d803a021a424c4df109121360be8e5e8aeb127c2f288a7035a21242ba884d0bc636d42b58db7110a217402b48858ad61a2a2bac49f0bc6) (q (ReplayFast.packedGroup 6 0x15a12dc08900ae17243b0823f88de3c3a0fdc089001e1fdc40085370f1506c60fa81ff00de003c08781870112015c2cb85e303f620042f281b1047e3c1439a846f0a662f2ca518ec903ae0ca4ad28e64847f07d40ff806f001e061caba41b18112003cacb408981120be429a800f036208fc12d8e26847f08fc17c85350362101c38b85470886124a2a3c2f9011255fc70b4443801e058cabf8ecc880f06c404482f90a6a14cc00788f304b61ec476e81631ca9096e72881631db506c617c85330fee1ff42cb87d1047e07d40ff8535001e02240c3851f086e178c2f285e9179602cc258825b03621ec45e18ba684b70be429a81f50bc607fc0078089030e17a461284df186108fe0fa81ff05f214d40078089030e147c29987e90b2e1ff43fb85e70bd23c547218ed11c36058c11f87d1184a1124613423f85f2147c2998f450f623d02044c2f90a3e022411f95f91cdd08fe04484070a8e1c5c2d74089886e0be422184410112147c29a85330fd2003c11f8ecb1e4a38fc78a8e8b065a00e420382710fd508fe21b82f90886110404486f9047e101c12d8546847f00e4118800f100207fc1c482f90a3e14cc21b849b1da221dc7a28e8d1e8218d413887b1048608fc434886f10da21ac77388731086248448d94d70e3e1c8432b89550dce0e6475d8ea72b420f24078830a8df30be429987028113017c9c4856b0111096e38b82f90a661fdc3fe85970fa2096cabf8f3484b703dc2f185e90dda0cd4adb895d125a237437c850b0b3a096a38bc2f90a661fdc3fe85970fa214d43f4800f0bce17942f485731b9237742248ecb1e4a38fc19686ed2a1a4be44ae45afabf20be4abf8e6a89bb1374a864547880e0be429a8533001e10dc7ae8e511db61bb419695f91cf218d4bc7892d11ba12c4a868f30880f151c3d884072bf239e22a3c40705f214cc4b3440785f214d421b800f096206c437687b11ca23b6c79880f700720cd4a8688e711c654aa0d8c2f9086e12c429987e90bc617942f48f251e6a15cc25d8ba71b8e02cc2d481b085f3003c2f185e7124a14dc291895b1d923bfc78786ed080e05ec020856f0eba1c5c9d38e650c6a0cac38e892d11320be49d285470f6a07447704547924a101c0bd80410e2e003c4ad85231dfe3b2429b8f0f274e399419586ed0bc6179c2b7875d0c6a1c74496889905f24e940d6892f123624cc47f8437093616bc2b98efb0a8e3a8c4aa8f0a8e2f178c492840702f6179c2b7875d0a6e256c78785231dfe1bb4007830d12d6399431a871d125a24bc44c891b05f20d0443242f99d9207fc40083871d6a4edc78382f8880f249429b895b1e1e148c77f86ed001e3b242f185e51c22101c38b830d026e25ac73280350c6a09f44b682430f561ed44368bcb1dc224841a0871d1d6a0e645d24717924a14dc4ad8f0f001e3b2438b832b12dd1c5e4ad8e11124a14dc78785231dfe003c764871712da25be9d48e6492db00d413e87ea8e2f256c49285370e2d101e4ad8e11124a14dc78785231dfe003c76485e30bca04bc099896d1cca00d4195827d0fd6101c2d4859b18c525b64928133275125ae02689248f7f0d043df496982f62526076808a924b249422f894892cf57e473e4965835a57ea4b1d2cf117e226407a86ef2c0218cc967889111860e64a50494983fe003c400859712921504abd83871d9238f47878eb5065a03d4377896512ce38440b1811d108624cc4b149678dde03d40078ec9065a4edc74483692b6a2264496896392ba3c2a4a4c94912c6259671e8039261639924b1c03b007a4c2c716494992b6258c4a48e6492c7256c71e85211dfe03dc0078ec90efe178c2f383290ade056cad095f110823a2443682712eea3c2a4adc45f1249255ead080f12b5e0d0c1834955855a1cea49ec93d12aa38d41918e3892ab0ca41978ec6927b397c71683251cc120eead0811b01ee20ea492c7e9124a39a449e853712931dfc00785e30bce15bcafc9376927b1fa44928e691dee003c76584370936165c7928633127a150471f957b259e0cb475b88bf118603d4377889912422244b0083990e3924f631e87e90a463c54376893d12921ef479049498fd200dcafc8e14927b0c34a1049258fd23bdc0078ecb086e126c31b803d25c2231c43889252b2a253c71f832b0a6e3c92492c00f0fd23b2c2cb81ff0bce20042f2827104fa3a2c70a95f1276e017c1c393652acd23f631b8329129d206640c8ef3062e3b12479ce2b0f62389a472c65f0d0d0bde1dd82f680a3183c9fa400f80a2015c00782531ce9217e16486071179213630382c89093126477d4051801e014421b85970bce17942f4878910924e24709981f0c7621342a0449f9c06118c732405184a61ff43fb876f11420482007c5e30bce003c02887831dad0146028885f1c06003c2998e65093e399470187e908c639a2465c5491c2901460288057027a1fa446588e51dee11b470a48e580a2015c09e8549119714cc0074051801e14cc472800f1cea178c2f387830ade056c0c288cb00a209862388e1080a318ac73a827501b610dc24d85e70bd21184b48894f08de22fc1868e151c0e21cc22b86fd00a2007c13048e58cd6558400748659dc23c2c21b849b05621edc958873b10c9218e2cd8c4290330c7c1988eb0858b0b14685454988be119c70842c59a1a) (ReplayFast.packedGroup 6 0x464007801104c217a42bc961108be38fa008c00f0076098400885e70bca17a422f846b00b2555c02b813d01923b2c7928633259e258c46388c31d6e2114490955b1e2a03dc376811d0e3a1d740ba40598bd2179c1309557001e117c2558f20801f07d4130958d1dee0164064800f0df6207c09e803f01da4c2c043808b003a05ec1b281d52bf50166130958d1dee207c00786fb0bc6179c03f85311c7a147477f80f70ade1d74130958d1dee01640648f0f100e00442f285e9274e0d14732844b0892113411086350072359c38e892d121e20a4347808f08f6212203fc2612b1a3bdc0c28345089203247878ec905f24e9c7328089002217a427b84f91ad62e1c03f8cbd04e23a2417193ee868b0984ac68ef7011200442f385e909be359217cc0110fee2004a6d8056851f1844304868684c3003c37d852d051e015c2358260851f1fa414785491ded0a3e3f4800f0df614b423688ca84b7182434241ff896a52da0d8c4b52581048619f824a81b70ce412440898022178c2f385e91ad211246b84059885610b477b4011aae6003c37d85310022036c02c8789103d016602c80db0022003c37d85e30bce15bc2968185093d016606d801102420cd42bc813d03ea022423180588243003c37d852d0192036c2238011036204f409041b180b2015c23080db8362036c3f4958d00ae02240fa846f00b107d6007852d0df506c600786fb1cd21fa4ac680571c0611bc2968e6481b7032471f83351e4902260648e2b066a37fa02cc0c91e1e0cd471e401180b20c340648edd00223b1c19883331cbe38d49d48afc802301640648edd0022397c19a81191c6900460d8805901923b7400786fb0022397c19a85311c69004674180c900b23b740088eaf001e1bec0fa80891db61eac303805701b617942f3955b1da21bb42188afd0c863b240ff849b259e22fc7968e9d0792232411fc025054d07fe31380db0dda10c42f185e50bd212447668691094a4b3c45f88c1121e246c5738af109ca1ac20fac05700b2003c37d81f515fa190c76d8ec903aa036c02c85e50bce0044757955b1da2032476e86ed08620c3400786fb0bc6175c24d92cf117e3cb494d8e9c83eb01640648edd001e1bec044ce5f066a38d429d864480230164186801106360c6418b80891caa39f40fa94d281135584125800f01121bea008c011021e0ba400786fb2ae608fa008c2e900b2003c37d8011023238d40ff823f8a5e219a0ffd81b0af107ee00993d483eb3b747338e7c802301647638e39002220647308e6715f900460088e38824338ac78784631e49016602c812103630c34125412180b22bf41968057061a03241278f0f25ba11bc7154059801e1bec064853100b1046600785310df50326007852f0df5022629e8e2c80b3016473e832d1c590166194832b1ca90046007853d0df5003e00781fb02ea0042007c01102b6178c0448801001e1fdcab68011011215e402c816300ae048413c853301920e4408c81b12b1a07d42328ef683eb022402b8437093618a44a7823e8363022402b8437093638447018629129d046600880590192022409083690a66003c40081ff04a60e2402b857902c6179c2f481191c22381c1a286fd060e007c23084571c290466008815b0bc6179c2b780430c821cd494240c98a6601640448057024209e4008857902c6032408c8e651c2218acaca958d10d24d4c77b41198192046402c808900ae048413c80110af2058c21b849b0c52229c4a788bf1c0621ccac694d71cd1046629980590112015c2bc832908d63992064c00f0fee07d4ad2842680b3003c02c8ec90112015c2378e0908c20be202cc01102b6022400787f70bc6179c40080c88023096c299800f080e0464044805704b6048413a844329563abc08782310c5617942f3955b1da203dca54893d100207fc12983890dfa0c3418283c91d3a10c401c81b11c12088421b849b1d925a44ac688bf118e3b2c439887100b2553c120828f0021110e203800f100207fc044825b0242094c1c48057023218ac11080db086e126c2bc853f0a5649d47648ed11d5e10acb4888f70dea22fcac38ecc880f022412d9561001e20040ff808904b60484129838900ae046413a862b2b2a0ca4a54886f01e2210cad695af10761bf44ab425b84b6022440187f70bc617a437287ec84b70224400800f0fee1e2c08c81b100ae3824715832b0ec21724aba813326ed032629980c882330464a58825a8233022412d8afd29a6046402b800f0b2e4d1476485411e1e55ec1968eb50dde39b449688992c020da473a425b823202247328533126104660d8808900ae046401d8afd04b5046604480570362046412dce032b1a08fe2308e688233022402b8e7501122bf4a6980570c5210dc24d92e1118e211421d800f0b2e1fdc2f185e71002094c08c878b0a8215bcabd93772b1a08fc2308eb6847f003c07a811d06260c8476e4119801e20040ff838901122bf402b8629086e126c97088c7108a06c408c81b5047e096c07a811d08c20c4c70482f9ab1a3b2a12dd5a51d6108fe007880103fe0e241a2890c8233046408d80f101ea03dc18695ad2e7a3aea0d8c089036215e402b800f0a6a08fc2378ec8847f02240d885790bc607ec2f3856f026614d457e853700ae096c11f832b08de399211fc089036215e429a8537047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d48f14a5f84f209fc8644a5d88e211b49444a57aefa0abc4494a47948e0ac452382ad2315264e52b8992948329047c74a5b8a5e1f4a52ccf7508e242ea52bc98d055a224a51aca35219d28e651c82ad056244da525ca4b08e211b48f149939326290423891a705564892520ca411f6d295652a8471148d295615682b12d01294e8bb90f5055a4762528c7f32a79293e009801d25aa0932526c6050c1e5c4c1264a4b9f9611ac7ea4a3d8a8655f251dca3d055a28ea014c0290add29265248f7b055e3e02524c2ad05623ea2523d7ed21bd2916522911f08e23e12522c46508ce3e32521ca43249e11c47ff4a4388ca119c80c4a238146288a520c2ab1fcd28fe8b3915e947b03b47bc4a3b81da3e4a51cd0c1055e431a51bd1830556476251ad13b0556455a519c49b0ae928c67f98467246128be7c282ad1f5928b634e87a894571a7c151475781ca1d5c21b96fa944f1a7c0644a2392ea58fa116c775103a08b408885af0d3e5712510c2a1137a15e24bec00f12fa022250fc45508ae287630294e49437115422b860529a1286632d875a942f205c3e94a15892610dc1b14a138a76388a508c757070d2836711816d0a75201e41288a113fe1f1c4034a0b814658a24eac49313a928262259312940f197c37f8998940b203c3b54a03816202ac3054a018c6618dcbb9913293ff18e4249873c83b343ac593846303b11b0e02386c293fb325c2d4859b191126ce4d98fd693f704ac01749f9a3ca3f5c23191ec937326e42bc49f787a6160c78d49f5820a146a328c0a90ca127b634f89ec93e757dcb53911e93e300fcb1a864093df14ec05f49bd803a26f24f6c3d10545121e243929e93d7156426380888d2b208434a49e9801e116a4f3c6ff04cd1f3e3fc83cd07151f263e487ce93cb1fe41e6838693c74414872832120492786057899893bf5c540ac49c1a206270483d49dd8ede09b24edc0c90ede1d5c13649d986f603223aace0f0eaa03924ebc0492c15275624f854093a70a9c4dfc60f137d1f3e3e780c893a31abca304545a8ae15124e7c62908b127364e690971ee6118c85149cd939a11bc2308f6c939b3dac234908e8eaf1d5c3a980e48b27068c2c949c9854e185c18549c5a63627124e3c69d019127162798bb893830c748d747278e4e0d824dfc6170eb51df630395c48ee71dcc3be80c8937b00940ac49bb886e49da4dcc3cf01112136426956e936f1c143d449b5936a3f7422f8fda936b119c2369202936711b48f2436986d254fa2acc0690ab126c67d3846d22f126beb348b8e935b4e6c08f445188a215ba4d5d17908d646024d4d6712c363fcc2308ffe832b46444d481951f5926a623084631f6926964d489a51fc926a64d289a788ce48324d2c46508e23f724d1c4711f9126260b681770111006e00d89892405268604d8ebc933f026405b499d8cce4f6a4cdc0992db526661368649132f0dac04449958abe2f4a4c9cf8f08e244ba4c8c1f903e6075a4c7c7f90fe21e2a4c6c98d1f0611c488c498d88d611b47c6498b839e071c0444989a41a11bc7ee4987a3b60cd4836498581fe23ca4c1c72b06c926060bc85e292ff00cc74b497d8aaa115a4bdd10f08de3e024bcc17f02de14ea4bbc17f02de02224bac171030202224b9c32d222525c629d80ba92df1924044496d81de039c044405b80b65aaa4adc3a90fa1255e4ad895692d719d42c64967820605624add6ff09c634ca4abd6d316ed253e31a80392ab124f629a851f20e924c63188635217d24963d887ea9223159caee490d997a137c65f48f7aeb62e2a479c437060d0ebe9fd83af0cb61a22473c4e109be37ba470c4e11901233646684e11df923366b584f71ad1232e2c588ba91931b84b80481f81da207a45dc69d0931207e0458185103d229e2c49524910b1edc2fa487f90022daa433c3db054d207e022881f0dc6219a43bc69310fd219e0458219084e58d423d48658ad6022a3bdc77b040121264248dcf09c62ef2424c4f92e8920ee69b84df1a8d207e442808a90331e6c0d5411182220322005c62d0d2210bc2b986ed1222180c46692950015201e412844a900b0ab487c4803ae46138c27c8ce48ab3156445d40d181a25c52400c4f91a191ff60f994128fef052c0444767a7621d9c81347e988da4c9a3d6c8d72fdd1eae3d584f709c22d8c46b8ce48f5733d45b284df11ae339a3bcc3a72e91149617e83ff0a491c762b080288e2f035c16e47038596394a37fc06700c6022237dc4e516851be619096008deb070c04446e78146022234ac74f2d651a16671859b19d1003e00787ac8c83003c9a74629801e1a520e9c00f03a517a6007981c8bcf003cb0f45e5801e3bd22f1c00f1e5517660078b488b5f003c9594183801e060a2bcc00f1b11155e0078de28a93003c4704547801e573a29dc00f2e4d127e00786fe8927003cc0b4491801e600a23dc00f27791136007982a82d7003c0b540d1801e0342225c00f2bdd1126007934c8887003c97a4437801e5092203c00f25410ef6007945e820b003c0824345801e155a17cc00f285d0176007805c85b7003c16d42e3801e4ab2130c00f2665080600783bc83eb003c3bc4175801e4c1a09ec00f2551046600792aa8193003c4024089801e080203fc00f0dfe585202cd2a518cd015e00787ad08b1004664685d8801f) (ReplayFast.packedGroup 6 0x26a4158801a9aff1b2c1728e291a210db636086a906d935ee6568c9d0726326a4f6c41f13da03226bac65d13d135ce370867f13d2134c4ab4d1da8ae57721c7c39d071e34726b8c0c908961b526b6c6d31e86037cbfd4d6b995230e46578c9f281a2bc26b3cca909f22d625f8cbf109f22cea5f6cbf117da2fca6b2cd2f07422faa5fac4d301ba4fba5f4cb2f17ea0e5c5f44d63889603926adc1d101793566b3c84552bc219941c4496780d203ac4b343858da635621c1c3850ab20e0a6acc0df05b934de7098c2b0cba116c9b186892cf238a431c8d1119c134ce615865d26c61a2471486391a220d9256cc2cb1a4e14941518ad9054134a625b809d11751c863908d10948329245204d278596369a3adc0c90c521d6a68bc01d03561bfa671ca3904ee2922670c36115ca0c2c00b8025020625b405b4ccb87fe0b7ca4d4c97992e3e2a661d6fb26c132f6a2b82e6996f325c7c582711f3d325e13e82772195325615782b121a5323e59082e6991b306c3548c1e946f28dc88142d5883e10744f694c92e160b54064838113713226083830a990706ac00749fb813602fa390c09d096d1c6e39085f70e3504e609c89fa99030b84b294bd981ce046258fcb1f17c60e4c5ec4b1f873e2c7a63ac09b18cb0b3cb8f49859efe3f6418f83351f7626147b34c63af624412621c2711ec130c60a7825e984f1bfc9f74c25a7de007c6424b1b8b462ed2281cb1b0a062fd41ce8be698473f4c3d88fd6981719743434c0998120e6c1c78be898132f541c88c9c81a7034cb674987930e43d25fec8252b812fee083830897af2c8405e8bc3904257025d9d6512c0d2c8610d8821084d27d6281839d1641175e2eb89f50a812ebe9ad92a4974b343c27b8d0c971f48fca93912896832d0422d4b87962e044c47048e791ce374c27b8dce834b06945394a6f87e229ba27ac4f52ea12d465a88bbd09d2373a5a8c4e509fa2eba3b3c63524c9069601281a501110d661ac876696932bd48874b41a68618a258ccb1909d65ed259ccd4309be34d259bc6fb09fa39fa59ac7c708952cce0e681c501112b3e04d8ace966318149d04b078b922c1c2e48cb707322f5a597d627072a3472596c3951b212cae25b84d31e052ca66148bda960f0e84583438ba0f2440418e91ac834b0e2c0d284c2964f5cf4083c10702060222592d78319ba19dc66f4b23938e125a590c38f18152c7e281839119952c6e656963917a9205640a878a961f0caca934ab390362aca4e3c699138d2bf65878afc9633337427b8cda962f5d0461184df18592c562b688d696275e1466e4b0fa6362e7c2738da0961b2ecc27984f116c92c2eb31982f170e13945c541e383c61a92584c45f2145113622689dc8df72d1437d8b40960f0e5c5fe4b05967e306c27e8c18960713b426b8ce696033814a9a4aff87aa53ac185460f8c1e181c3434acf8d3e513c56782a695fb2e746cf84e91b6923e669684f71a551c263ff87fb0e1215b212dc61104b5238664188e1191d1d4647c8c950cfa311a386d65f1db2597c386875095f715b42694af998f219e463d4af7a6861dba57acaf5065e0c5c8334af5a36e0c7484449fd8bd627f2088c81d0221258e19089628f870c6c3e14af3ae1258924aac63112a91cc62d38730856f0fec15b4ac58e0a2b12578c20725ad2bbe37e95b08ef3052c3bc47e7875a1f9a32ac33d0ca905a6259816894ef1c1453b4aed85ca0062575c66701912ba62818ed295cf10546eb42ffadda0bfa56dc32f066241f224ec4ab093a47c2568cadb15a12b961b082bf06c9217600a885c95c70634a264ae186620c6c8764adf870e5bb41b54a11942208ac1c14addaa221aca56dc4a9095a479256cc60f003a09aa56bc56f0a2654a230ed6ed0c392b568f091e908c63f4a569c4a523dd2b468fc84ab23c11466181851906092b3e1eb83628de31bc40d54a17902e1f5c2978a168eab1d540644acd801212cc2a04acbae7e0c0a564c04729d928761348a1d04cd2b1e3668662958b0f341824ac380261bfc4cd962f0fb12b0637f826a957f02a4057802e957b12847f64abb8ade148ca944ab9aca65e5a55bc79d142d2ad638597e295671e6c0644ab1af2e4d145254aaf82865efa556c46520012aae2b48ca895532aa413e8277218d2aa67c082711f312a9e5538aa9221e09f47f24aa984fe0a0c7c04aa7a3ae43d41408fc8954b2a947f2827722a92a9614182791f3129fe53f90f5218e09e48874a7f94fe09fc138915495473da481f8273204d2a869a2977c953f1b9436386c903c52a763fb964327092a6e35286e49533176c1c44a9788ce445254acf9b04e23e0a549d3271f952a462ae8ca4951f15bc3ac96c095135cac5444a8d8ede09a2545c0ed1ff92a269fe850e950f39ccb29952882eb183c30b875b02e92a160e2896c950718a44f44a2d885e51d23bbc6e525f6577a3a3c81d0dc21ddc088449f8192127c3a38a2c950303bc4b685db13cd29fe8a1827523ad068e0d1858e94fb44347f18281243d29ee2cc85a7188529e605480af14e516262c485408b5716942d54a7787b2041c18541a187c6068447983de94eb1e9ca734a7386d600bc0448107071529c67e991f7050243fa537c80d275929b65fd8255181129ae67685a1188916ae2d58c4494d301147884a67a7ba15ba531d14521ee)) (q (ReplayFast.packedGroup 6 0xcc419796b0899717a428c84cb15951b563b786d4924f203c4938a049a6f400c13991648e0b1c146e843d981120f645fd4ce3ad96163a57bcaf704d5331ea358cfc990b10f46be4ae1833e163a07ccae101f1320e13489e714ee1dba2c3c1090b0d09ee7c8913104f643420d0c1a1060a4d642f441a187c606840fc93591b352b86570912d062e47423aac7f90ffe1d525f8d45724f60e125f4c3a712912cd6097936c959b073c0e386ff14e92a5e0e5897094eb073c0e385e4903309a43b7879d04d2099c4f3876f003a007c40c486784fa0a0c8944807865a19c6b2497b9246611a492243d78146219a11fc69f07ae08fc2ab427984f20a0c7cf4595802e0094aaf824c83b319d42ca411983b215ac08c41d98232201c0978119100e07649b681490ce11aeeb228ffc8353554c35d81a914e9284e5ae8d3309f2336a506c1f907b926265a0801d003e320a4c2c0971311201e0ec82e5185619c641286708dcf2cd4450417982f201b20ecc1190ad2076224ec17926d90f4e04f86e6871f567443542a385462a5c7c142a388be11b47c241d982320b9410c8d9107a6076408c821905c2364437082e5054628342b0981f2ade0e3c12593790ffa35d4269849c8547607c0ec811905c2364437186e105ca5f9c1ff82a3261634dc09987fd09a612744ab438f9af60e3c2e483971a01076608c82191b220b940ec83d3aff2052c50941d983b204646c886e105ca158410c80bd025e07143fe8d7509a657620ecce130232364437186e105ca07649af840f100e16fc2e78561096e027405b8d11002e146c56641d98dc61b844c289ff1c26046410c8d9105ca00642b08a1908922b140ec812f028e061a0ecc1191b22086417086e113da11242b086e305ca1b5c208930307a635d40ec816d82da27e20ecc56104961ff403f8acd136626c4b2c81d922fa0ab45f88c9a93f314ec6884985b03e046410c82e11b220ffc15186e32fce126c370856102664de46ba930b13f226c4b1682ad130a35aa54fc0ff0a8d09be37286c70d92078a0dccbe92c45008e01181b904dd2a6e3d88de88233046499e8823043e17c417296210232208ca1b4489998e32fc1c88bde832b26a40ca82ad2d2904662448119103a2a6c2448119103a0b9400c8a9e945f0f5c6cf472b903a0b9400c81110a8d18660aa8dfa845b117c800411989121a0417280190cfe1b8440e8775019204443bf82e1145608b408c8f3704be59e43ab843703ee07c40fe814f2c8a321457d8427067e35cc172849d9006453c6f2846d145d046608c8bfd0912207437082e500321dd439580c90d0219fc33a877f1b690466244881d0dc20b9400c877502221cac340867f0402104421381f30efe17a4125926b045a03241708a2b017a046430c80bd09664a7c4868ce312ad08b624486e105ca00643ba8111103a03241708a2b0d0219fc3bf86d7045a3cdc12f875703e2053cb22868f190a271c213830d093a0cfc4d989b12c5a0ab45f894f699c31a4c6e4422d8912207437082e500321dd4088872b0bd2092c340867f019219d4100877f045a33845fe8db5ac2e07546da95050abe2754a204db5903a1dd417280190c3312dc4e389d50c313386208926b146e21fa4dec4f916d51cae244980d0dc220743ba80c905ca0064088877f2616157c395841d19c21c141b08e23137a14ea670c2e5017a4c2c37080190eea04443bf881d0c3233844e38531096d1cae3958db49bd337a421f4c95992a32a26fdc0dd2e8d289e51395c49bf320946ebc2e525f65762526ca4d08b11226244930b05ca09244129807185619c2011d1e300463f2a6b3c69327c902860508496930b2a4c3f4845f1efe3f34a93865d130934ce27784eb16c52fc654987e90956375a244c4892f2e2cbe4128ad185ca359a338d7e11ffa4bec4e74489965e2b44172856f2cf227d440186e3300e59e4709981f0dc20b9400c8d7f17e20ffc69b8ce10c721484338848897e3601c2138d3330412cbe37186e115a20b948a78de5303e15bcb3c89f5300e0b84ab78b2f19c60ffc69b87e9145f117c5174b2f965e2fc26eed7c323f92b465688a4a9acf4bec401498591420c344c24d2b9a5613e45b74ad185ca359c24d8ad1017a58845fe4d67b03e0b84ab782e51bba359c0d7846d14a537768a78a931b5e1a4c6ee87e9035d377617286d71cee375e6eb93e4987b31241cc8c3c9b9f45ac14182772271331664d8ddd198930a65b484f319f12ca662283fb19f12b4e6148b2917fe0e7460e44a38946373c2578ad2963f04a40e1800f005d128e8f291f9094647c228bc5172bd12c1e291852106ca4bfa395c72b086e0d724facb1f13ea2c1a6f4d2db02c937969938a949bc7168c6f2413f99a204fa6efc5310a5e0d92671cce3229d35966b28ca09bbb0fec61d4dd7807a3dfa64ac4e71945294ebb791e490c716a44314a37946e32545294dd5aa025bba6e9c7290e6e03926e7d1e1094e477a6e4c63129ea09126e3cfd9066a3d9a6dbc4ab1fb536d61ae94e106c92c7e58f8b069b6701ac30e41ddafd6077224ec49d2fa247926d7d0d3226a09cc7d34d17803e345a6d4c67b1a91369e6558caf0d4e32826d1c7352875367e34f87a89b3b1dbc5604d59b04635626cdc107060d364e41193f08727331c67b8393197d364610c8825084d13562ac84d49b13) (q (ReplayFast.packedGroup 6 0x52c4126812506be1814304809b2d0a0c2cbb581a88baf5c54a7e8ddf13060d6c1858b07290660442b68dca87270ec418bc31718fe0d1c18b817d0ad6043410b82e50d160e4a18bc2490ad60d1c086821705ca1a2c18b83939ffa2634bbe8a4b24f607b4191936719890c5e0b9856b021a15a41a382170a760b9434580e705be25b40a688cd18ce264c5d2414daefa26346b58317029a15621a3c0ed068e04cc20c810d0ad215ac29b8f3d05ca1a2c7fe898d163e292c93d81ed06560e4c27b8cc08ab315647e1846b1f7d1566238846d23810d1e07684190ad24e340a493790ffa085c2b0810d05ca156420686bb045201241a38a03024a027412686050c1259142eb94e70ff613346e546bb883215a410b85610ab20b7c2b582e50d164de44f39797081a0ffc9c681490ffa043420f8ffd2bc226242b684831631156620c856b0ac20434172868b271a05249bc87fd042e107c2ac8a030c2a1aea2accffd0ab25784b228a830ada198404e8b2315661e9c20847a3a4861db62388ff28e0f1c1c6f4471584e24572383c76d1b51163657a84799d362d221fbc3f719890e9e172868a866f2f4c16e83852e6905360fc810715dd04360a680a9016602bc097810d042e4b0407695be860b00b451284f714510536076814c80a34e140288a10829b012c9498217021a0c140a6814903fa14cc17295f50ad215ac29a868b0ada578419b8a031b950cde1178479005a574450743058a6a061a0d0cd8f18da168c6c5410d81da068409782170166043411787150a5a4b0430480e70bc60c140eb819917f60e9c1854305866e07143fb8304821b0684059812f0a66085c0ad852d0ad205cc28f94b72582013c303860d021a075c388836306b21f640ce843d2b8a29f43ed8d0509d63432086c0af038a04340678b3285ef1a4c17b41a182fa0682245c2610d15114ea41935b054e1e8c2c641a1876206140b9856b0ad214b4299821705ca552412781a107560b7c20c84230096039cafa853b13de1f6422988cd00b227145da8d132f55114e1ac8c8309165eacbc68c8b04f5068617295490762147c0b9856b0ad215842968533042e0eac16f8419084600ac02580e72bea14ec4f781a10ada5cec220805908a625ac3838bdd9982243627b8cbe8e0f1f643838de507ee30e2383c7d90e0e3c646428c8b148d09ee5ee8d7304f5122e245944883430224486835915fe29dc0d04de98eda32b23b3c2432eea1d9a6f3c4a1299d34f61728cd695ff02240838afe99172b6c33e8cc71a7a1d4262acc55191529f653e910d236a421ca55921e937f066c93989bf1645375667a8cdb0d4e33e26a3c1fd021a1c9269ec5a30b5233b264fc1d11ba932766f28c3899274c0c1bb8e048ccb199422e4c87a41646cc190907e990b329c654859b195d30fe1569186835306a42eb47218e4202f2537ca6f16992ed6bd384c9055e5e321f9cc571a8e0fcc6914abd957a3fca5cec7c31f552dde80e84af202d2d5e25784a5214d2b9e00c802f1a7a02da54bc0bd008e2a5a537cb6d16ea2ddc5b98ae716f5261e4c3854087ef37941fb8c4a8f271e4c5374509993e32bc64e850919592d4e1fa83e9187d10b6215842d245510f621e8c848d7f16a42d38ba28b572d4c5a785a516ad099613282fe887b1afc21e85991aed15362d58de9189500462a6801118ee324c2cf8c8695d709a4331934315d5233e4678bb51bd62e72467cde7119d37ae2cf8bbc9bd3169c67c4de78b4a16645db486790ce404c13f8f8a9a7b192408640d181a220e2005c4a700150bde15582f68e635114193454d8e62153257fc0a315fd0a4e57682928f870abc3e145178b7a145a64cc4031d7d0b6634d82d8919702944654a2980320b9451449e184222782503c22b140d2666115899894f3084453c4c918cba5eda540c22b15011e5604e87948b9b0c842e642f7862e0bda511c09f1445322e6a38d3d0b46315a61ecc6512e52b6e56d8c911932166c64547e39dd65aa43f18b7697970e845e54bc5987a2f126f2c3f907ea32ba6bec3eb193d344e6898c4d0b52343265ccc65019104a609a8129005d30ee77696ee95b735f42d4859d1bd5261e0eb8199033e146a4b9c23f01910f6661d8c9b07de32e206fc6d301be0f6216cc2d92d9d1d4e30887532df50c9e4c38de5064e25cc8134327864e0c9481b4987930e2b6c882833320491d563f987549bcb0ca4191832b2119378e0838302924f19e4493454dae5a1532383d087221a0cd4911456da53e133c368845a82171c1c085856c938b4a94b2989c48adb1c942b6929e8f831f042694b0988d62c225d5c4ed09ae13bc5d54109821200ba6dac72509a5367e27b89fc9af3367c5c684f91af1367e27d84f71715121e0178725090d338e2b7967f19c52ee62308fc0963f2ee4235846d203516860e58b1e8a9b36e42d08de6828b1d0c0a2854d2b3612fa0bcc179005d35f66f18df09af74adc2a04afd806e00ec7af44f5a54a13d24e2c4cf099a0374bcd44f595fa271427a4c2186ea0ddc1ecc3d92a4a02225eecbdd184135ce199903298430cc480d827322d92f76198828104ea3e925dccff508e249125d4c4f909ee2d92506c02b09062bec50693428df71bec61084e9185913d627a8ba909b62ee253dcbe517ba166c5ef46d58daa0322392c0d90e4929ae53d8a6a9ad7) (ReplayFast.packedGroup 6 0x11c48e9405180a20b148e98d0502b60204091906b06b226140d68c531f8e524c17383ab1b21314e68290f318a637da4c2c0511a0a048c1ac808123760b148e990f3017a126c4c28fc71bee21ac48d846f238a012c25a92b523aa47448ba87b712a9261604093f528a2524c33389792811048e040805123760b148e98d0521e6011c091899f1a2202f49bd809d012e126c8ba91cb0556115c4c2816b1f8d261668290f3055618ac7aa886910d64a6448d94fb23a9048e09180470456083c0e186ff130a00ba091c08102463bb2566c1d117b2585a028c2c523a601447e3965308d247220b6c08102d901469fa95a329261064302814b00a10b1668290f30cbe4fe413493ef1f8e00748ea82c515b20e948ba91b106c20d74156827d159214d424d948f23890b169f780670cbe09a46c5868b23aa4fbc0318067003e007400996530456341487982e51afa30ac1718213159a2ccc6b08359184e47443ec91bb033e0ac41624d8b875a237a6bec6e11b692cee5b58b3b07222db26b1c5db11bd342e9a284b6810b01840424d078f122362682d30b23a64d1423591c498b73cfc4a44c5988d6474a4bcc9792601315e1338be927a1314e961811a98a300fcb1a885d121611ea28cd2b72a521462627d6792ca6388261cc32f258930863f994d48f971f2c3e284931ac51bce0fc81990de52f9e1729389178f022c08c4805a2f620148f64b5780f22d725a6d50506112c1e2a98a82939718ec47249bda1562d5c84a84a721211f5683184a520bd17062e0879b1036103c3ea476b97ce26f46878b0709fa13c42728b6b1a0a341c3b5867919351dae06a874110220f943b58447128202ccbb1890908ae272c6854b078eba140a4dec2e5137913560fe84d4935b0ffc0d548f98102011c2f347df9842366a3afc6090c0a1d7a3edc0432fd11bd697f94832891115e22b8bc701022d342b484f918ad115e37a845718ad1d5637780f513591bd637a8b4d12a213bc62746f598721bd42b38c5a8deb0b9462c867b0aba314c37a83a1101e1f7c1f28c51088e235a37ac7f508ae1bd462b8c510d96316427d84ed169a4f7462746f589c6138437a4457960e13e422b46f598b2115e1728b4c86970b9447c425784ae204cae9425799ea203c67b412b8416095c0b340218a6251fc01040cf8af20f6c3aa869b2bf9008607680470436020417282df00421a2c2b785351ffa31fc2a9965308ae0d2c1a7812b0056033c04487db1326085a22bc047043602041db8e73045e03fc9d280cf0de90086076804701020ecc1d687890a6a157c7fe8457004207ec00e85a088af086c040845701aa179c0e185d8842f0b9410b4d7397da032255dcabb076d2e961728ba49ae3271c6b84cb9a89e32e214fc693053d35ae1b083ff191104ee0238081016604ea68fc66d0e31344e066907c9a0332fc27c8b5a86430c84b0140698aaa01a2043c017003e021a454c1bb11525a72646c1f91a8d322e1bd8268990b014c68f4bb39766369a527c7b10e3654449584a4d949e293263fc5550add04ce1bd81328a13142492392372132470c8cd842f0d2e0eec2e64c6d8cf637ca5ecc08117b131362ea87d897db1a7c1524baf8c7611125c3cc7916a713dc63b4b4981020b945c34b0789ee3162433c017280d1e866f18d9b033a1e8443383e2934326840ce949a925324a42224af5896a1f62556caad224a0ccc8164aad86620cbc85646618136319a0acc15911f1030633080c0953b2a742388aac953b4944233901a94fb4fcc7d9460b8c16497a0acc4eb09da350a034c06902b1286e2ae8a1a94e30dd45384a739ce6055c538c10d0111296e5888dbf0d5236ea4e8c08105ca274404082e519192956110864d001528be2ae8456942303ac28d4a0f81020b945f64601886e28bc06445f98c0217e435c4225844a002a45dc5bf11761f42500c32b0ae909e6314845a814b029413c952493b35da413889f293932ebc5f8494d8b92343468595511899219eab789a10c2e366a3edc09b18ca0b7c2118755885254921c9c46b26ae0e4a378ca0126491aeea9692c68c3745fc87f82ad23f10f661ec8b531afa30e2305d129055a468a2b2ca5508e248922add7312e010e4e1c991c322be48f432796f287ab1dfc345430590ce29c213cc58b092d085e65484f71955053613c901304ee45a2051c0a3020e0f544e4414599321bc2092c2d313b1043605183d52a8e2fea074c7550ab5020608680e9024a15a44ba83050101043609280a9015e04bc08682290c160ec4124410d8ad6049405480af042e04bc2b0810d05ca05140c3860b029218544a68026828b0ec410b8125025e15842b580b3021a039c0b98183033e2ccc1d580a90bc60b7c15082e52a9215a435d8447071a264c0a687071a1234342e481451a010496076812485af5c0c539413385ae0322093c7f30ff2296ca1441258ad60b9434581250296049c30d860d045e00ac20c8a10824f049410b87db024e04c4067814b0a761594099810d0ffa280e0358ffc9307038c3d547fd87564e149fd87f30e022a7421347db857a049235dc2591b95049607681248baf2c74284c393248a18b492143938c4a189c9234347865e52a20c9c79d03250c5e2848c9a83531cbc3914125868e00ac086821705ca15842b4831702660e4c50187fd26f253f4b8a85d70092)))) (q (q (ReplayFast.packedGroup 6 0x328417284df1a12339a26fc0ed05ca341427084df19e9342607682e52f76341620c947f2a92340e29689929943108c26dc2e51956328cb3684db27ba328266dc88f11460792666d70b13d92226a11888905691356729857914565c2c26a80c8991702a40e18c5986d625b240ac24b2b4a205262bc04528dd0bde31882f6984b00141224b8f8686130a5a4c4a116910bee19980f50dde0bea5a4cea9095a14b492a4a678102299a3fec2190ff908fe3f8823e86bb1ffc1ae4b39808a0212595c0631bc113563ff84d495cf017c62b4acb8806370a216c42f085928363028a0c957707e459549e184562782373cc2526c119463e686e6845f0844328410b845e042a54dc4af1535077632e81dc847f1fec11f4a9797aa02045ac48f58f3a174c20488f493f30f4c15249ad935a47ac2338fd4935b11942388fcc92632aa4be448f78a5a51fa3a9c80b0ea5234eb438b388fcb102c4d647bb969223323afcf7308d63daa3a3c6db29f11c5638a91188e430ab48c2463d9a1a13e4537416f8ba22642066c0cd02dd184e31e88e4819b184c31d80cd0e421d7c309472198164292384c573094e1eea309c6131eee011485e85f300c21c22342c62b11a64a7443889191e9219ec973461388e242f2066c0cd02df23dc84d40cd8e420b9430990590096582c25a809b217e126c06684b1215a1a440b78f770dae53e4158908d289e4bcc05b93e72c6a1f9485c943508e242f43718449160e429457384bb0d091c869a290368c27033485f869302de3ddc17286d7268a40dc15694f909de2d62066c613217a05bc7bb80cd20fa09f439040cd8c2642f40b78f77019a410c1398721a61640da309c16f1eee0a0481b93452d5d05be172816f0e42426a0b7c16f08d642f2066c16f1eee08ac49882cb0c264164066846d13f2426c3a3863b271124c6b2990a50ebf05bc2338f768c27184c16580cd20b1184e85f816f1eee1d7cb2990a50c2618ec231909a8c27197c30982688ebf05bc7bb82b905964164349930b206e00d449882ad05364a644348245061a23943af841906b127e6165905905a627e49859037083242341b193b10556340a066c65f071a0ee406682d313f201441dd8d1293f30dccaa69531003e155c3c386e327010336134837300a20eec06648f788da11ac7bb816f21791c860b790bd1daa1c2623290a48bb34a746f3416f82de207c84d845f214916861888050868b16cc2b743378b8615ba171c8f709c613e46b441cb8efe27fa09bd1cf171d01965e9838500ca0cda094c5350a621c8454b81cb038600642ec80ad02521bfc02385a10a620744a158345025e04dc29a852305c6046425b8abb103a1e2497d87090dc91cc607580e88e131fecaf495de85c7176429a8531096e2a5c0e58019015a04a402385a103a250ac09b85370a462f9462c95dd28ae36d44fc8e530ff60b8c6e8815315961c24b1d87311af131662ec8531152e072c0e18019015a04a437f81d128560d14097856f0c32577254bc1cb038600642ec80ad008e168429881d128560d1429a85230ace4f7c6b087f10fea57a46da8ffd0d06578a2ecc047017602742988a9703fa17646b085ef2bb117662ec855d2bad17660e88a9703fa20e429881cb025e070c2ec8d9728fe15ba4fec9fd2fb12bde41282e115ed314e920901508c64932606d19d1f66118c8cb4b1b8b522c6a4fcc01903e607f404b80dd025227e25f2cbe51a2214c429a809d096e02f25f2c13704912cb6302826a872f0e5c5f28ccd073233fa1cbc397165a30da1cbc3a1072e3032100d42926e6080261dc5310be130160da88958076047c9a492e08b3f225467c859f19b522562cc88948d0b1a146724ae7899a0b642674a5f94be298a564c81b0fbd29a6319871e8fbf086c2134437886e1f7a4dcc30d25360c9a4c2c4c3064d1dae2e48d0d0ed634224b2c74f1b820f441e482f48ea71b04354943e86030c043a949458ad232fa3b7c7f90fe61dbc645435d8fe60ddc47942c5881e5f7a14ecd9105cd09fe1658c0500c6019c20e89b884eb20e453a80bc82ff1b6c2fa417b8c7253a20b8c68b271204620b5c32d1121045e14087ea82132fa49b840518212474c0b5817f003234148798051228204248e982750c5611ac23291c523920114030808502b605ec0c0818502e241ac8d883290a7600bc0788965022d05fe08491d302fe11948e4417f84fe05fc8e2427f821231620bfc0810212474c2388a691f8d05de07697e8821304240bf81771f8e11b48e2863b0cba2364464855f03b905fe0bb8fc708da00248e24177821205be076803f2fd104268e4845f238a472440f84671f8d0146028810903663f1a084c16f0212474c32f846d238a18ec344416f8212474c3c4805180a20b2c8ba82b91c9a3f1c8ea8d0521e646c413e816f006a18c41568693048221a494c8945053a472c0478177159241ac1b095a882ef12c423691c482db05dc0b6416f9a0a43cc8dd835d24d60aac64d4109821205ae2388fc682130144168816b00be08ac01f95a301da4dfc0b7817f12f22b9c084808882d701441688d05007e0b1413f835d02d60d82162d1b100a20b4468290f324d60ca4835816bab4603b4b1a816a84ff014416591751a0a43cc8d8827f007e0b4464d82ab2376568c076963512e9048e5ec8c3a80a30144ad18fc7058a) (q (ReplayFast.packedGroup 6 0xe34186835106720d2400281b326164d141a785d7093614242fdc46d1f85142696788c31242231c42288bf113203d437786f906420a94a4a889114d2489440482030f62584ca8d8e4689b74d14235834fa61606cc1a88b1f261606cc19c8559000a17ec0da835126160ce41a7860309b64904921915f09661c3c918864d10be142226dc5fb0c0600140da83512616175c24d87b30c8248fc8ae84b3246a136c42f91988c8317ec00281b5044e1bbc3018471085b0d4498585d7093606cc7f78ff31fe23e6c25986db0f661c3c7f68feb085a1a4432686408c071bbc1138005036a0d4498585d7093606cc3018fef1fe63fc425986db0f66193c7f6842f0d22190648789190d61180e985860308e2490a301c005036a0d4498585d709361ecc238923f096648d426d919901360b2430382a7077225822fdd30b0bf306cc1a4977c8beb089c48b87550dde001c019871f1fe63fb47f889210f861a447d586030c9e217c7cd45e1a43e49843d9925e8afb03dc35d4545974e168c42444df8c5a293a248c62d0c6648221fec7c305f648da152c63301ea1bbca9142398f6a42da002d30b000a0d3c0d98a58839f5e04238875e82ff1df41644037a6b6394c7028544800b4d14985800500920d441a780cd039e1ecc01b862d06720c34152817f16921f5411386ef0472026c4eb82c9017e0b9430381ad2b8a0ee434683fd195e29946a588b90d4619ba11cc6ef0f6618b418684912122412c8c983bb082e08e448c892d1a3e60c2248c4a50f86413a0bfc2a502fe00141a8834f019a073c3d9803706720c342f0857d09be12422bed045209e15f482545e180920ce4164899b1a62181c5e695c4854b0d441a48723054915f637787b30c5a20aca8a4491869e0ce4248906689bf1ecc31686930e76246420bd2991132105a26dc3bb10ed0a9624d800506a20d3c06681cf0f6600dc316834906720c3426d86b912324a6444c84df20ce425c20b905508da0a9226fc03706a20d3c06681cf0f660ce418684df0dde124226fc62d0d7224744908a6514c24bac38c8673195d136e34786910d2642a482786db013655bcae28d4b05ca4fc49388e00882f1bbc743417f82fe0014685417f86920d44002834f039e00dc9a287d9019a1ecc4de8d30800b02741a8834f019a073c3d980370c5a0ce41868417093612cc258800509221bbc38f892f123605fa248c46b20bd00161a7833909b60d441a780cd039e1ecc01b862d061a1bbc3e1871f125a24bc48d85f90d7217ec98590b520aa425c3de80050c95105e0e78351069e03341a48339049a105c24887c309b74c2c8334491a616415220bc6db06720d24126809d039e00dc1a8834f019a0c3420b934525ca417c2368f64882f1ecc31686ef0f861c7c1c9892d125e1a3c46e891b261a17d42b8951920a215f42569052872718b456e871e849b1a8458095c4839f0d3c1a4810980924d14441907f08d6422201bc34f069200dc084930b211104261a78349006e04240e7824d1ed1073e9a2846f20fd00de0848351069e03343168339061a1ecc9a2885f006e410482f884d26160b2437782b9212e181cae281cf1ed63d644178874806f04241a8834f019a0ce401b86ef072500de084834f067200dc1c9d30b0592419c30395c5039e11bc7b24037872611bc1a8834f019a0c341c980370f7a04243d9862d26160b2485a86072b8a0ee438f892d1266226446292ed2cfa42c4a6090a887270424235930b054b0d3c7b9824d81da25e4164955f039f2134166834901da5c1c0ce8c5b12ee073c3204109869e0d249a2930b049a0424157846b20fd04261a783490592181c302930b049a4d140248351019a18b419c830d2092411482587b3044e1bbc21582a51ec603b44bc8109016e40e4a97864f0726413c3488603124229a21c9cbe925ca03b42598c5b033e108c24c877713920b9a152c34f268a412c1a4930b08de093684482af20a904ce09982e511a6108c1268d3509ae4f74696424d82660b94469842327ba5a82099c0db0832108c16f82e502660934076954901020b94bd3978d176a0ac404d82a518ca2fb4522898d0c0e032424892c1096a3b3c9e397dd255e239a126c0ed05ca0e4c06d841905be213412643938d160ecc125424da68a3ff452b8a1f0aba092416483b314ba406433e945c82670b7c172965302664d143098ae71ff904ce16f8423083204cc06d808105ca03b45208d0500fa2c5a099c2e50136349c5f68132828b012405f40db89be105c164860508b2007c10d805705ca0b7cb9886090c0e092418680492616036c04086ad149a287cb29824d2b324d1420c84231126154c2a780c91196178405f8145096e160c9a083b909b6295c52e839320311786a9797e31dbd137e20b934501da4c2c7fe424d882e4d1410d8081002a58fc441824d0c0a026402b8ffc882f105c23ec2e516062c4a20bc41708464f7220bc2df09be0a2c20b847d1a7a13dc6728ca9196633e435480b31652222223ec2e508f9105e26f841908460b7c10d82e5082e33f423ecca10b9e335a20bc2e519ce0a2c65a9423112e1b142f08cf5101a0b9465a84171ca6020407396eb0852526c064873f0fde1e446778e05192611f49ec85bd020e2bfc28885b913bd30fe68482b1187d342686b82af220d328620c842305be1f5c5658a2b09bf) (ReplayFast.packedGroup 6 0x1b8412d442d841e25ba1f7c4fb09c22e621c9c6d31b950dc636b8081097215a43f14363808a05da1afc005049d09061b1800506bd0806365945717e90426015908b07260dc483f8109204e0fbc844863b0482197c21681b11c9a421c7b49389138a08042b3884910061ec413e80cd0f0241b2216c37120fe012c1c9834e84830dc483f804b072609041a7c4b11bf90906841810907de42241b8907f103e2a8c025863b204e0e4c84581b104820ab4824809b256a31947a98991253e0d3c9f58802869f577448882150d060d3a120c37120fe0fbc844863b0362421c845881f1ed204248138035154618c4120886b1236376c3d884178a6603321fec06b2a950fbe1f784711ed10fbe1b8907f07de12d41f7908b02120dc483f908709620ff406687b10fb201141c9802b08ca42040308b390a3e061479d81a3064e0d946bb43fd86e214cc83f43ef86e241fc0228393211614cc2968445019a421c3ec8605095a1ec45d1846509f242046dc8f0d16710dc62368f691c9a11b47b483ef2bf211b47b483ef00860e4c844846106e10fbe813903f08da3da41c9846b2112252422f90811b8a19740d98563114241b4193836504e234021eed54b059600743b78d72878318ec605439381da0e4c1728f69078218ec343865d08ce42021e0cf6908e242221c9c39320fd0efeb3b8b78872711b40768f6886e35fa4840435195920b9a191c2d327dd0c3e191830f064a408a1a4c6cb03ba3d2a041c0830906550a19cc39f2c990c86002824885b30b646b942ab8f621c6a152c2e5178d0a7e32f8cc2825b04b481e424d8682590a0dec1bd05620aac82b41bda06a0abc810417f987e5de2069c725099d015600292dc801b0014125400780f601f459f4005a61610b412686ef037a00140698033000e0c3402a862d0f664d14152817f08de00343aa871f035a24b4217889911ba465c19083ef0db60e4c3479193261a0274af98571258e4652006c7b30c5a1bbc15783bb0d260c8420b889b123224b444086b30e320a7c336800d0b99089e172808117c105fe113817e854b1ecc31681b50ea9089e9a281bd049a01543d9842d000e06cc00289170f8606b4217889282ff06f412680550f6618b421686ef000a0c340bf83211132189a0bfd345037a10b41dc83bb02fe466202ad345009209342168007000a0ce402a808f044e0c8444f88431c31089e21681bd01a60ee41dd817f08de469a02ac24d000a06f40698033085a03d41868463044e015415288990df20c841b383bb0bf2468493d913a854b00cc41f80710239089e21580f5044e20a4416883f125a22741524339800a09342168349064222641a885d7037a034c003830d06710d260de842d07720eec0bf919a86730124377803301ea20fc496811f0e3e06b40da83fb085e49048cd93c907f90bee30b8496849b4d141a8930b09b506f600381b306924c2c027977c81a7001421680f5000e06cc1a4833906a20c3402782fb01a63fa42488fdb037a09342178fdf035a12920dec1b3000e013c1a480d31fb60bec1a88fe9000a00ec186842d0dde1ef421584911c16383407a8227071a3ea434983dd259e224444a88bf1186080c44c890f12421be4190871f02820f041df87af037a1d1442b8853114a244c329837087bb0bec1a480d30366001c0278db681a70bec003804f000a10b40d9835101a614247fa84ab03660d441a48005000e10b417d80d30a120c340278ff501ea0ce41ee862f11291296252889487bb142418681ad1f720eec07a804f0bf63fd4157804907b91426027830d0dde1ecc5ce803b0f7a245c3e18a69035a3ecc4998049118a59f49e48fae81a70bec003804f000a10b407a81b306a20c3406985fb0f6617d448b85088bf73fd480b8b770c5e3012069c5fb03660d44003804f0592275c217930b0c0a181c069898b2c8a19c22fdc2fb085a0c34377862d0f6617ec313c92d0e3d17ee21685fb00090bee003804f085a06cc0028351203a3fcc17d8fb70bea240441f85fb91320c842fcc3b902fd0bee1a881b3203a0014003804f1fe610b437783491fce0c341dd8321113e22640248843125a240453481ad036a0fec80a82fb2792401a2fac1ad085d14263d9862d085a001c0d9800506920ce418687c31f564c2c12685f487bb266c9e483dd20121294690442f809227ea216c04911060ce40d993450ab10d3e1de95c4800f06cc1a88509000e0d3c9a28ff4869f11c49858509000e0d449a29244800f17e423881b30a1217e431385fb268a0d247ed87b30db60c3419c800526160d3c00386411232165c7df86ef044e12cc2168fed0c9e10bc991464189361ac434884b31fd9001e7df86ef01ea1ecc24d84b71fde02744ae87550f8624b449780071126246c7a7864a8c071ecc7f145fba68a17e428481b30ed917e6284930b0bf24d1492145f98a124c2c0d985f9268a3fc22fcc005006618b4284834f26160d2419c830d0bf21d543d99345240d17e6019862d238246dc3d983c70a3e4732284c34f2616126c0d980050672142496788c7108a24042fd8339000a14241a7849b259e231c4228901036617e42378fc48bf317e4002850909364b3c460891b118624849858351163a0c343d9871f0bfe1b6c0b245f9a61610ec2fc4509a6160d4421d84db83662c7a1a7d30b03660d449a28b1f09b6))) (q (ReplayFast.packedGroup 6 0x33434b892520e9016e0bb906f096203b472685fd011604b402d856910051d060bb934520dd1afe31c879082ef05dc2368f6682ef00fc0bb845f20e11af60768c508c9f41e4327907b08e23d9c28f853320ea03344588221001712d42589077001641ca356c2130d591a5e118847105e5160634b8281055a12843a34563847632ba20ac26913ce3c4c54642f385e611dc6e342f39efe579c7af422d8d7e11b411642898cd201ac4cc41c9871a1b8cc0382890dc60e344fa821302c2570417082f31902197c5608e21039235842b742f385120e344fa967905ca15bc04588f702310a2637186e10cfe0a24172801902221a04c06808b071a092c3bf82e10dce570408c8535058e23dc17985632dfa1054648456380320b8c20acb33038a012c28f8d4685e7022c0fe96452dfa134c17142c78dc20b9400c81110dc617a4618849085131b843fc85ae84a7071c05780a918b10826108942b00562afa07ec18d051a03f20f2c203073e5ab20ddd40b0ecd05061728b5c80a735544408c4118f2014c6398141169e4624430414198f20504440805318e61d043ae8c4115f228144a088ed01022f24b4b8447128621f449c888f109e1384557807d18e2076c14482df11ae317c22b86bd27a60ab449341419102214c43b405380a631ac4408141169e0b940408c7910ea2f2433b82f3128621f4620807d05120a1c1298d3908ae08cc63041418aba1602029c053179202042b18b4e80a722040a08c7900a62d3c44888810732050463c87430cee281449c88a3111e079462041419102050420a82e5169e06ec10488a9108e0ba444788970fc2202463e82e118be115c06282c70ebe0a2c1468189302631ba44bc88105ca2d3c46a867d1881224616f8c5e910322042f58b8705ca2d3c27c8880911318842d7488198f6159c63b42f385e62d4a43ac87510c321845e44877979221d61d08c4090a7214c2b48c7685e70bcc2ae8c7290c302045a784fb18f1214e04084f9169d158e2b1858189f231da2bfc9c50afe16046ce484da54a01940538cb926b60f3c4f54835866218d43768d510ae624b449a88dd10e23094286482f803a36ca416ccbb19361aac660482b86425e323f7c5a519d91d5e17288388dcf09a437387568fc71e2c4c7874f15191cee3268ffa82ab1164b9081550e750e3e318894f0f620e3a243c2e50032121a3eac0352eed1afe91984671fe9168e01c85a289bb1bb426e45cd922a2c6c5db859d1779168e4a7886f108621a446e83350fd64b1c2d192cc8b5716ac35f975d17790176980803f267658d4485805c88ef0ca42e643af88ee0eba38ad0ff2a4e478223bc2e518a10ebe3bf8e130c7211dc39e853303662f9c4508561030257c41d786c905ca14dc985835b0dc61c543ea4651a686112223bc533036618e43bf8be70ca211da3eac03f08f518ce31992e08f9f1df42a380250542041a3e6cd6d05cd1f1e19e8a71164d1f0e96d89548f5f28e451a475b8aa61d6a3c8c77f27010c26207830885430b3415047878a6604623c0c37f0cce09b400f85568613174c37e82131036109c565833d28560c22287c2e50032143a3bec2cf2e1517562ea92e4806300c445b476d806252ca3b3c03110c11d7e01888348eab1f343e380c8877f0efc27c84fb1a850b6e16d8d9c8dff1bfc1364745a3f643fc18f91aa8e7f263c2264437886e0d6239dc98b29851cae31c849301c91c7e32e88a08e331d749c4424f86ae093a38aca1914ee03220bdc0ed02f51b16b9d835c8d7316f4af4417b805a0844040838d01ce02bc054817b0d720dacb3c861d1316097c3f985f10add1ae635c817b01020e34362930b154a3e8c59082df03721b4e42682af1b9d1b160bd86b915520e34bcb80b301020b9456487df16420b7c1cb87f10d0606e4ab7914f07e2374435786a91b291ae60bd838d015202bc05980e7005a02041728b3306d61ae4441840b251e453c35d8c090736274235dcaf31a1e357c3578d808d735e5c2058248887b0e344fa841f300d05ee05480af0166039c016821102f658bc599836b05be279a0bdc38d015202bc05980e704220b9421e88830cbe281c0ce86c30d7205ec1b246b985ca0e343ef8b2105be1fcc12d8bfb053d10f60598211071a1ae435d86ff033e071c36186c5268a2b0c1828365064e51fc21e46c594061aee05480b301ce2784302866925823ff235cc0a901ce14cc50189e10cd23ff2263c45b098e4a5a359d7e125e51ab60ce840103ad1a8e3fd8e59253d0986130981e8d4300fc0e3847a85db274c65c4205840a0bb2339c59728fd19c600793628cdf220c1b241d38d3e074a336c3eb15c5194e49587668c8343ec87e857321fd187e4f1861f019a0c74028461f863e187a1e2c18d0789189e5318a5f0e291806aef82dc8bf7205c3cd844a8bf30ba4385810f048117d665584e119451186188832920ce417c23090608b9b0cac06644c389865ae421b450997522d8c27d8cf489b7020417344a5aca65e6c46b442f8f0a35c2132c66704c90f762ac831b86320c6c066435d9b960b94aec42d981fe0cec1ae82d90f0e31d41ee897304c22a7c21783750f9d10be3c3833b04c22a7c3ce833b01fe0d744dd8a9f1926180216cc33b01fe0d7421082d9084610ba16cc37514e20f4c9ce82cd05b21b8c34144918dc21caa217d2771376) (q (ReplayFast.packedGroup 6 0x46c08b80dda22248947f3828101b9045e08b8331066640d208bc1c1217640d47ba8177006a045a0e0c1c1225625fc7c741c181ee00e49628e9724be0a0480a411ba03a44cc93280cd24520a0407b8c3881bb48840e0810881b3286c96086050aba116c06e801d2c8a181c296804b0a6a02fc599821509fe17c498684dc817314b4111851f0472013c2999127017215745e9834f2f4e07fa05cc2390a3e02e402791270446496c11a900f05022c6205cc51f0a6608e492e85352166013c89383350446496c960860d0c46012c17283a7201e20f4140886f01b2210c3658e2925f6207405c81ad258a046c078815b08a200ba06cca1b06b90346b1780d112da116405d80bd01b22cca202c03905620cbca77405ba93e056c02d43a7967215841a7d4b90c0a52f211cc239069e14b429983a70fb2101496086050446013c204855d17a652f426644dd8fea4a7a266d7ab0fb22eca204c4eb18b90d3e2968533074e1f642028223069e178411c847111ee575c0768603202d0e9e960860500960e9a202d2c10c0a012c20283a784720e9a202c533044612b4202852d0fb20d3c3d887b7244d0d3e96086050096088c2968533069e13dc47b8db8880b12b496086050096088c29685330db60d3c3d887b7047211c49608605009614cc1d38ea11fd108e617292c10c1a18140258238869f0d3c6de87d9074f5914b17896d01a24ee4aeb434f85ca1acc5d184e309f23694c1b8db884870ab46704239907254140ec84590e4a17ba11ad2c10c0a3a82111c63b0cba2ebc34480130abe52920ffc51f0a6a07fc238925f24b649942d190ba83ff403c7ba901d0b4640520eec32b0b410766025834e8217042c004c0090c76236c20481dd0abe2362085c2430216076417284cc81b7036c3ef41d987821a2c2b389831221070688885a3243505de08487b30471042e29a934502161e2431d868b0d12196c202863b0d12196c00488d908121a2c08583a7103e07fc22483b111ee10641d2842119c6255c12087d914ee075c5208f4d00f61732085c63b001207fc025853506ca0d8428f810b0d161a24172865b089258d41e6858f081a4d0a085c5350c76012c00492c106c20d942b387750216272cbe683c1051e16bc20483cd2bba107405580e70c3a3222085c63b03fe002440f856b0abe1e142b3851f044605dc08582e50cfe0d244b5895b10922e9c32081c9185607048a787b1192d0706170826a82ef05dc138827d103e042c00481ff0c760c3429a851f0382076411a80391eea3d847b7871909bd08d631a824510da248411a900329e2403a11ad78f28a61ec43ae9389229d076613e900b1ee21bb44a380390742527a0e0c81f0a6a05dc138827d001207fc11a82430382105c0ec8a7c882f401c1568fae83b3207c28f853502160c340ec87b1201e3dd437685732a1a238c2be41d98486207c28f8535021618d418681d9055a403c26e8f74848718ec46441d983fe18ec960881f0a6a088c28f810b00120c340e08f631f263ec432f9389138a272c1e3877b12d6159c17285448383090c1b24177903e042c00481ff061a07647eb8fd31f9e105c15881af1f92026c63282970a6a16bc0e08176882f1ec431a94c7256200e448e800b124214a4bc78fd083b314d41398035103e042c00481ff0c760c341b281d9229e452c8a488c90f62531cbca824383820a5cae285af303d07661b281ff0c76088c08580090cbe4e244e289cb0ace2074172895b109209fc4ab81d90c361ec48f841d98096255cb1a851f03b22e9c121827f0c35090e3d8857323e9042e31d92c1093600241868535019a042c019930b0486105c1b2850b0b0209f4bd891f311ca1a4436b8dc904fe1c822c0d10504ee434438784672241142e00485810ace142c07182e52f9a0f043d5450b8a12142c40145818c76002434588d905ca1024266450b8abe0d2220bc41700121e241d3868b11b23d2c266c8f71005105e985810b08ce1e2431d938911b2458c1399120880b2b3c224424384864804202810a8813236c266440588ce341c9294243801249640ff9263261644cc29a80cd021600cc18681630486047407b8404848709f4019883f1082237443682430bee5434202c51f24b9042e9858535103e407400490090d2207fc80b8405019a18ec960849b00960c347c880391b921b5caa48f91061a18c40668039048a21a494e849b20121a446e486d706c2042c47b88d28217402425c810b2b1e4042202c81f203a4c2c7c882ad05623ee47f4809b052e31942d783a72e4a10140bbd81f2b8904b64f3819f15d5016e51e850a801705dc837805b00160024839400b82ee41bc49e817720de105c2049077025a05dc837805b0c761bb4a5b907b0d2218b43d8800b0d0e1b5c3588689123a1d745f7422395da10e2005c05b02ee41bc323865f0016088c81e440982ee14b4837412d894241ea02dc17720de41ec02d84ad0a5a41da02dc741204a41e483d817720de016c303812d096241cc20488bd208e160462b8f6688131d04812817720de193c81e412d82ee41bc02d86070e82409483d804b0bfa0ab4158904720da27ecb0588bd2b8a1024172812d176517f683c817720de016c31f80cd20f61b6c2968d2d20ee1accb19405b82ee41bc960817720de12d483b90790e82409483d805b1ece0a0401a85330a3e) (ReplayFast.packedGroup 6 0xb941c6894900da1a2c38380c128fe14b40758bd5195a32ac7fe880f088e0f9454840eb8436108c16f8133018251fc2688139053a0b94036868b01aa0b5c0408949083200ac09b83b704a603aa09cc76f138a15fc2598b2281d7134406a978d01d61a8cb8a855d01020d1413c8258826f04cc06084d128fe0a74172806d0d16035416b80811292106416f842304360e941bc978d01d61a8c2ae83450b8e0964b8a827881d7132429684d101aa12e424d80b114ce12cc30c97a7046e5cec2ee854f0ab226341dd82f7106634da060c2e500da02044a4813301aa106401582df053a03041b18379076e15bc0ac8619015604e2060c29d00da085c04082e50e0e1a2c4a4813301aa106401582df043603041d283790ade056430c80b3093602ac058802f01d6041c9cf82410a6614bc39c8c55026d030604082e50e0e252406a802b076e2e942c6837306ea0ddcbc6856f02b209ec30c80b1034901b62b3813301aa0b7c1d6837907660b5c25c842308320a7410d82e52a921e0c036813d02760562036cba50102252401582e5071a013c1ac81590ff6378c3d08107093602ac05896e907720f8c22b802f03ee01b406083a71952158c5ea43a7905613244198aac853b0a7416f813301aa198214ec0ed05390dee04a8358853b0b94aa482df0266035414e837908322ed4099841907fa08dc1d3837a87fb10641d383fd004210640de842305ca264c00084b51e9a4f1c9b981b5165213dc62343fd8832159452043a7816600044c9437babea264a1bcd6530cc6134a14ec41901da0a721b1c3a5083200ac10d8047191623e216bc2df0cc204ca14ec3ad05ca1a2c14e8d0328fd0a7609982df01ce0eb4172868b04360eac1d2829d0ade055c76786190a760b5c0258992853b594c14e435196c62d845b4434f85c210841d583ad074a2094172856f1ba651a4290844f09862a1a03cc07b00f229ea14ec3ab06f20eb45478ffc819f349c165829d154e0de41bd8373084610841e980cf1d790a769bf8ead01020a72022c1b301da011499e808b1b225772022d345008a11040384347864e0d946bc4045808a11141b187ad0fea1b2c1a3856927ba022a1a3c81f008a17cc02f834701da14221a3c1b314fd0c1629a810885330ebc1ea428182125d3c194831321cd08e632e9644846b020468e84da8203040424d8231155209f41c68aa7046a0a0435f82391fb62c3c7f442818462290416584292dd622f42d78682846b09f47f3823115520e3455382390dae0b9411a8fe906560c14520954b17fa30aa11ac231071a2a9c37086e30dae09f47f3810109362aa411c8fdb007a197c01586390e561a3c140823514822b6434f81cb024e1122140c03d04664f92080c231155209f41c68aa70472197c01582810c720a64194831102123ef437e810124ea0dfc07287a508921afa14ccfe704620d1c52082990eae552a1a3c6bf0dae0c12140c27d04622aa41c68aa704723fa41958280860b3f6c255803d19c226d41fe8fa8853329041658ad906a21aea140cfe71fb608c4255952714820ff44da4239a96e57c47f4832b021612c425a8af51fbe27147f38fe30f6235bc25d98231fb908d6aa28dc8844b206c20184d483bb0e340ee91228447166c5ba4221966e1bea07dc06701f60b849f740fb8c26197cb2280fb0442019c35b868b0efe088ca2b826d06fa0d8416f85671615088e03393ee81f7088c345806727de197c29a87852c8a03ec0f8822b28ae011c298802f0be2027425b835c84470b940944221861a019c35b865f04da39ec0a7837d049622840ffc30d24d63aac30f41cd807a2bf20e0c03b007258aa003c00716ae2f6a0d1c07d257d05de2d7844b0d11046e24b8e590b0a114c4af4117967a609206ec3d318790366054836b166503462cf8cd90fde33ca038c0711156000205cc6cb2fdd02561818705060d023e06483cd0a8d01c60768000809f0c3421b832680670d94120810706ea0c2a008cce9199e1d4c6584001802214b4960851f0c0e00040198ae12bd2027424a87fb11ae0762019c01100024b04303930d0066013a035d7ab2c620c12019c04b00b607f4019404fa582181c98680110a6a14b400089910067133c47b835c8003004400080bd2bea5cec05c4001abea01ac96086230a3e14b429a8533009e52dc0258011201a27ec000803300e23e2c7c68f911f0e3dec7c2864d044901c601c8071202e402480d8fb9012a129c2b982ad0d0a1202038c0390dda0cd40389013200a3ecc156873b145901c619a86ed12ba24b449a88dd10e2543420b8936806703347af8f711ede3dcc52a8f6c800327ec05e80bf011e291454e80010066119c84e90a1209a1ec43844033855a119c8264001806a088421880f7066a00044e8807d00e220c43294001844200cc122886910de20a44218071000102e6a1e835c80d752dc0088a4280b72a140e68970802314cc02782390a3e14d4111804b0a5a4b0430286230c1a591405c80d901a208d40e081ad00220a64299804f0472147c29a8223009614b49608623017208d4302964501a207040d680ef13dd00460089263019a48a40da811a8023037408b805b002240d40da912a80b73dd40da90148023037419881170dda1f6401a80110ca61fac434817707f6237407b805b068d0046bd3828100d6497c0d180108383))))) (q (q (q (ReplayFast.packedGroup 6 0x1bca104c0ed13e1028e0f780a2821b07bc086415391e60dfc0474141862a0cb48114137819a0144189861e8237173427d89fc814334cc509405399120902020c2c5026e1e6c08d85eb06ba028406a808105ca165c27b84eb1836014c10d806d10360b7c3cb87df163205646a982251abe100c1cd81131b2a002c14680710bce01044d841378236028417284f709d65cda08dc0a105ca5e2c2f5835d01020b142cb819f2d46046c46b87fb2bd257ac28b8501157e054c27b84eb183636ac6c2854b11de2144af28b18823717ac1ae8597058a028406a8141098a08440cf800f0412123424782e509ee13acbc48137157e02bc5e98d751252145c14b87a702b2046c6ca8d53051a03b44494141a53e1fec9f3413781aa08ba050c2c50bd60d742cb95d701421e6c3658d8325e6123400c8dd30bf60ff2050c4f909d60b142f585ab033e575c1ae85970d96084c4748141170a028409b841903ae38a473141378dae04dc0a08b8504662094109816100e20b845cb84d517020a341a240a187360e74050856b17410d164d5824b21a50b162f582c5068a13e417288ce858b13dc27582c505ca36c42ce834900a50b1627584f709f217ac1ae85972bae2e6c365859d00a62d7440b82e1081e0b1409b8b81285206345c280c9088608cc5158d87172d0d26036928e868b13ac2f584f726a90c2640c841485d7296c69742bb96d2138c6744207840e33dc413821f195a0bac66f830918920d1467d86ab05762f8c101834919fe0fec4058e3b19e216cc2f84349840e0a4467b434585ca2d9c17584ef19bd0c261038bb119ed0bae103895119ed0aee103856919ed081e10384f719f50ace3cd85bb0f2d081e17284f916cd076e188945a81fb2f8433b8be28197161c04440c583b603145828bdb040e014c0bd80fd183e031460d8beb0d52076c60c89c301960b7c06a8bf90cc20a1460783f1051a463420c9182850b02a405780d5043613041de80f304b20dac4b3420797b603f460f80c518362fac35481db1832202c0d685a9040e0fec06582df01aa2fe407686c1287e5c543308c0f094a38ec60b955308320ffc124914e83b7031460d84fb167e159c60e867701fa307c0628c1b104e01b4a3f87df0b2e16cc1f382df17d6305c1b68bf881fb2f6c0628c1b0cf60acc21081db183a0aec07e41db81fa031460d880f05d60acc1c6881b074a301c3a181db05be2fac5fc86c119b6095443c892312720a1436f8765055a1c2c3b6878d0fa5076e159873903b50ace15982eb26790ace15982eb881a03f2159c0c515922c120edc0c508321f642e28b04831b50ec3ec40fd831a206c07e8bff17d62f6c11980c51836092415981db05d614f43e280c90ee6282460e83b70cf20ddc23c42eb83b609240c6881b01fa2ffc5f58bdb0466308464c8c0f144e0fa486a828d17f20b7ca8295650a8e0d620edc0fd0fb209240c6881b01fa2ffc5f58bdb0466270ca148acb0fae076c6078a270f32005c1f4854721aa439c14682eb17f2301c99f8dd283b703f415984210492063440d8bff17d62f6c119942915962acc6078a27182e1e541f490d51e9a4424146857317f2442c16f852b017a3d4c4b8418d81fa4dcc0c685392dd106363fd80fd17fe2fac0c683f507d2014c6078c751ba1063607e82b3031a206c5ff8beb17b608cc0ed96e88567206cae08ac90179076e88387fb018a06cc504897a831b50ecb7440fd881e014c201841901fa0b7c05e40fd981e06341f38bff17d62f6c1198bf9051a0acc446888710b6223c45780fd2eca0f0c0ed8c15036e3874189824921a503161728b3f068a2ffc050830907ce100c2078c0f00a62fac1708bf917b60314146823301fa221c1594309868a09241a4834517fe2f6c5f5823305c22fe405082e5017a0c24607828d293643521a4cbeb01420d145ff83e907ea303c02983098d1a0c2455b40a1882e30642b38c1f068a2ffc60e871301420b945f58bdb0116001c569867d04663e447ec800d203502865f58533068a2ffc17280a117b650ec0458007046604647bf8c8115a61dfcb4a40a1882e30643c180a0868b10c41728b3f05c22fe4062800701426034933805307ce0ffc5f58c0f12b203f441b40a185ca087c59f855d09c63054365941f08120d14c0f83492b8e02846ba84d28863306420bc2e509f22cfa204c2e5167e13e460c84e3306e30521feca8905290fbe1ae88d72bad0f9604d972487772e4c27b8b94870f1fe44f2838706822a7a1d3cb7d17ee352c6428d4c86eb209c10f8c3a86c703b443242d78dc21caa07ec88f115e03f20eec1dd0e890a767e584ab1fad0a4e9f7979b0dc9088e3a7861c842f0fbc6d084e3173d0856aeb8f4b2bb104ee36686cb2d7104ce406813b0476115c099821509f2082c2f5830d16b2088c1d68b7b0e2613dc33e876916f2250427589571212085a111c4f90bd6088c1df827b904a0b840b08c4e84472d64406820b0bd62dcc557884b09ee13ac1df8957120e085e09b8293044617b210ac5eb05ca0692099c13b02660b9411d84570bd606960598158826704ec11d845709f2082c2f58b6d09d613dc09b813316ea2d642cd95e52746079a09dc39b09f204e62f5821716b104ce059813316f104de69682e516dd04ce149895681d708542e581d680db0c8403640c1831a511a036c29d0102) (ReplayFast.packedGroup 6 0x33f40408a2905be108c06d8cb5018202cc06a8bb30cc20a143c78cd4804300841a48c46804302e466080c1044e0fd408980d71592008408440d7844e02e46608113035a0b7c5ec80c10806335465a828d083202e4660822700162ba41c8872f199211dc3a78369102a408205cc06d2f65021eb3780c080bb01745458ffd1156217401f80b7017206040438e4d0d4211ec25b819d033e4d6c17380d70f9a180205ccffd1516022a02eca8b1ffa542c02e8b09032d01761608a8b1ffa217401f80b7115650d402e80b903663934313405d85823ff4235845f00ba06cc4ec8e4d22c1017616089f300ba2a2c7fe8a33115501765458ffd03460ca44d79769030a01720d1cffd064a06ccbb44197a11e119484b4193a5320a6a0c6c3030276378a0b3d6530401057e34f83d682bb057427c84fb185905765a284f716850506410982682570a9c38b40b98a1202e440140f999f232cc3a98cd2818303040ac80f902ce129207cc12b01f217140a0851516f1050606084ef1a5903e66a585671a9220246a4849517e603e410181a51a7632ac38381a2825703040ac40f9818234b422b812b1a92084cc068d0f0282352c9df872f0b824a3c2078d431a7e0eb42cc85d311ea50ac0c6830301f1050622b812b1a92603468785670982350a095c45702562ec46a1412b834a34ec0608d2d092a2fcc10588110256352c0ae8763081e34fc2cc8ab5089d04ae408849517e6082c0d28d3b018234b40a184750b4a241c49d83391a1e102c0af8d1b0732050409585f9089d057e24a8bf3018234b423a81a51a762044483893b0672343c4759697088e240c47885a50416050c29285771a4a1fd420981931a7e13642bd81971a6a11cc0af875e8327069469d849517e620440608d2d08ea241c49d83391a1e15dc3f888eb28ee140435c40c192a203040d2875d092a15ba0b3c49505662fca060cd490476352c0608d250806064a060c23b1a96352406084c31a1d030625d8457034a34ec24a8bf312a2350c10581430226030442584a702cd03066a484bb08ae0fac24a8bf3022613143ee823b1a9625446a18857116656f406083c51a7e346c174879b05e9131611d8d4b1a9212ec22b8821092a2fcc4a88d43098a343c39784c90b3a16fc69f44c9841617b498b866c898b352411d8d4b098710340d4423b9a9212ec22b849517e625446a1820b15e216a448288551c8e069469d849517e62bc4483884b1042050c692823b1a1e0ecc1ff85250fbe346c5bc8cab072a01dca33423b892a2fcc253823a898312540998bf2897f114c35644bb92a202cc1df44a58ace352224ac56901020efa0d2c1a50ac22fca0d2c1a50aba0efa159c3a1195506962ae81a50aba0acc6a584571a862034252855f1a920784483884b114a24ec24a83a5097512561598d4b1a86115c252855f1a92078448188af120e24ec452884b101a125425dcd1b1a821d0c77c8dcd1955125624a92d0894b350c22b82b31a96343cb9c855f1a910ace2af82b30aba350a159cd49094a343c22b85eb0566346c1d297b3077d0ace25d89070a0a0acc69f44bb8732212c49d8ef908e212fa252c45702260c340ad84a7094a157c036800b19561c1c34581fb00fa4d947ea44a58aba1292253c39b195512965bc84f91a85077e22981de892b0ba417e94811a4905069eb94712fa504de30f813706560502175c2eb0ec240640b190ba85d703340b1901c83cb2c4417541dba67a087c41381d7909a515a0c4cbb105ca04d64a880bc81a30624068813509360b949df8b18826b062406893bf1a6503462cb947f031212542d281e50936165c06896e1033e23a465f8135071a075c0978bdf073e081c6ad8bc283af0e344748cbf09361ab41248ca9169a1abc58682e11952334c659949b051a45cc0ed90e0826b067c4748cbf2dc2084c24d81350d5a075c1248ca9169a1abc20c89c0826b126c09a819f11d2126c0978453193e2ff46ea91d8826b067c4748cbf04260f9c1f681d719a604d4b0584c0892b07940c4859716d2125427d8d6119f912560f28c28856b084c0cf845303ad0796339849b036f0b9458c4189831219cc2a641898b2e1254252867314d6126c05e808117be0acc6548cbf02260fd40c4879f17be14446758143040e129c477885103c906261728cf519521aac0408bdf04061e6ca41859119a606240db885911160ad414682df1965129e280851128ee33aa252c495188a50f42778b4a892b169c24a84f1188d125617284f31695123e2dc93f6890f4a9465141399952121c09c448d89ee32a2243c4f9195111e63bf88a11662196c32c875488cf026c65c446180461184b4a44598e5e4bcc31086b281a7034c392809d132d114e036812888a309cc3d7444fa8ca4e0cbe944458cfa351427c8b7a88831bf4644443780e20462218c6171432271a20bd37d088510560cf8aba8583092420a800505811056124800500920b9461580b7133e025c17082c9268a2cb408c8975054110262ea945081830fac06043e98d96121a1e1c7f30f0108963fc8224833707dc0cd42d585960b52052c9c701490a860769304813f027c1504377802620ba1b6c03d0fa9028e0fc80a2821b07e4086413b85ca04ea1b5c61114190da61d68964868b067c4df431581522782162c31506d108be31c87ca844b1fcc583419b8336)) (q (ReplayFast.packedGroup 6 0x3a43bf8639303e1a2c464818d02e103a6074815185ca0f52074c77f01d211e41a681510d1503a605e88a10efe607c297817502f24c542908ae101d22cc49df835c81d318e445086150e3e1dfcc0f852f0a6e3d4c29080e90e72065c2b793eb0d15065e32d85e30ca21a2a0bac52f02e905e645086150c2214bc38f863915f605d629b899082a3228432f817881a314bc25b40c78e9e4d82001c1510cbe031c172801900064f343638174818f031c17280190c421b842d740c782a20b940688817017a4e2431d8197040235fc21a80c6832f16fc2e78d290fa103460a8865f05ca03449e68b2b032e197c73d81c901f5065e599898b0fb1054617280190dc22224c0f8151016e10640c680bd277e114cbf1856f0c7208bc38f85211ea603a20c6c421083202dc17280192872285c2e797dd0e461e741a783b683035e8455e415185ca054442e82990d7a10243ec41518dc20b9400c8889303e4c2c40b81190a5a52dc299863b00122364025810b082e4df43ec82f10a3e5554bd295c507ce06042b796c12cf21464398815113ea07fc056894d022e06ba0c0c1190a6a236417293fb158a5bf41714053874a014a0bcc3af0f0d05d617280190c4207d20b9d2f10489000e00193cc80f30ecc03c406180c209e209dc4f72fad02860db80a0826b300c1ca8d5682630e349a285350b5e0d9419381350ad6045c0988b6b267a200209ac38d268a14d419383650ad6045c99e8bc3026a0f94520413590022cea098d3451482026c02584290596088a093c6e305ad034600c85d308b100360068789012a2902061c2d10fee1bfa05cc00f098d02de0be801b816e030c05c801b05c2106441283b1043202049f681730a6619ac46886e50d8e27e44c940b781a202e41d8801b11a20b8420c882507560ed410c808127da05cc093858d15de2c9c01280b702de25c2093c0810032607c9b086e113fe4f34117865d0a7604d405b40f388da05fa068c3b1010203445ad84f9128903461da83b10b9202e438582e107560e3404080d117061d0c0798765102215a45c540f3875602041d88b8305c22dfc12a838d1272228ca3e8561171103462e4870b00f60344143887b127e1da2068c0f309f20342079c2550ad213e46ab40d18ad2353a061c56901720ec441283ab076a08640618b31279a03445778b2702761b92068c21901720ec41da80c31dc60b841d5841900362344040887f02e627e459893cd0e160e340ad856101a2081c6548a97194a0c5c6578811041a113c07983e110c50346222858c818705cc05c801b0102106410c87290e6e143c29793ed003214ec4b880b71c3e0dbc1d4819b0529018e133806306f102e62b483b100360b8420c882507560ed410c808127da05cc29d8971016e05bc040853b016e25c44688019085a26044c587a1003e15e41ac887f1a02020400c8981189a04b40bc8bb50ac223647098986803702049f6801a812b55bcb75981f0dc9006e1d5841907620ed410c8081026215842b4809502e6006c412801700260b8413382c1030202e447980b50096034424786e5294a134c06181f90866049c0ba8233054505d622b8a6f136a13e41f58d22824f18f40bf846d1481034605a82c100260b8441285e501a21b940e5835905c5034600b80152716049c55981aa81731b843658bb512ad006e00b8825003602e4479401b85c234044128181016a012c1608013031a004c1ac819702ea0f7c9b587fb1662072c068845b0035065e0fc8017002a06ac93c8802831b0b0417088250032179421986cb07b234041ac852f1b5a124c39e83fd294a26d204ac569026215841d58419104a0ed404a8081017a14bc1b78991068a17bc1ae40958832020405e87110ad2012c10c81310ac20b841d58013002e005441283b1076a05cc0c0809501e606344c385d314ea2d047a5849708621dda0c6c6110c2e116c9868214830315e40ba89f8826b04bc040801906de26440cc817881b71c8490040d781ae2ee47e140d788c611bc8e340d1998a0fdc64e407981ae159c0108a29042608240ea82c101b6103c172841901a204cc0e486810cfe1b842d781af0c3619d403c83508267207413740db8802084c1708ccd06d21d3451040d78042159c5fe8789103a2b42068cca917aa326c0998cae81731b2c4014073831a17a2010c07319ea008427c8b6480e751fc2e38135004302e4623802119fa089c06083fb00e6034467a880d00da2c8410382df2e72078465a8cc1120e240c425893b115e51ec66a852519923be4b46839900de268a068c07300da4cf2039c0c10172311c0108cfd00e603442cb85a928fe33d2068c0b901a2008467e8c4707f6035c42a890501b6252c67a40db844e02e462382030042079c67e40d7810202e41ff85b5037e311a068c2df196a008467e80b9188e089c1018cd528f622d4484894b25ae33d2039c0c105be32d411380b9188e080c0108cfd19ba2ecc06880d707fe01cc66a40d781a2008467e80b9188e0fec1138081198216d40f5885910b6222c4a982b70b6e0c7c1958419235e1efc00540b98172100466a80c100420b7c65a828d01660754a4d8cdd176603448d240b981720b7c65a933d19ea089c5908207041603043ef87f1004233f405980a9015e039c66e8bb301a211d43c9890319aa223cb04828b18ce508c67340b98042) (q (ReplayFast.packedGroup 6 0x34e68c84e51a29033e21d80ed06aa0d5c19f81cf163e258c2ac40858aa61992037c2e50f750156b298a8a807734e40a081b90d520e5a019c2e500761a2c07780e70abe00ec3a796ed0ace152401980470d8635d4069835c8067157c01d874f2dda159c3c2803700de15041299715294a00cc178825906b900ce01d855f0e9e5bb401b806f0a82094cb8a94a50ace0b94019832307dd00ce076803b006e01542af874f2dda01bc2a082532e2a5294116930b0546159c04080c505ca0a3c307953304be021400589b3066a2ecc35d815900fa0bf40198ccb035d01be2a480ed00aa157c01d874f0ace1e1498582e5051e183c28d851d0f3e01bc12f8239054602144d98ad500823172042c081018a0b9416f834b2ade2c64076807d229e09c451d406f8cbe01bc16f8ac080df067c4539715064501562b3803b01da1e1401b930b05ca0a3c3a7808102b213b427580a11b96039c616807d030201543308f37035e05eca7e971501de5a249f78c5d229d01563c282e50726515c052823912d900ee545803b132a00ec0768a8b0e9e0ddcb76875d1ab2035452583672cf2097c2b6814f013a29e40178145008e2634bcb872d039e5654194886d115a0e8a01dc055007603b4297806f010a12b43d14085a47e11c47f7406f88da11ac254901280ab00ec07694b1131a08c404080c5151603b452582e50a6e073c0b18b251fe20b7c55c88fc80772a2c040803b0ade0154b3c403b9516087401d87f30ff21d6411293c72dba09e201dca8b1ab203b42688a4b007605ec0a2979700ab0b7cb29403b95160ddc6ac80ed09a2292c172802109da081c076808105ca0314569839f05fe4cf40e1804705d500d601a80450476082201ad22500760154bc6977d006a08ec025806f148e0b9c0ec960b07ca4a943dc870c80df5df40de803b00aa5e3401a8021047601bc274848705cd01be11d8b5880ab096cbbe4035aefa489411d80350d22021201ac23b244a01540b5803b00de1b5c01a822f02ca07649528d93100500d68878fe5006a53e46e4978d019e16320b5c06f244a1b5c01d910f1fca00d48c582430a6a16320b2c23b13420f92037c03b244a01bc523808d81360692037c23b244a0154037808583b24842037c03b221e489436b8fe50d2253e4553978d2642269a02ac1d9169100ee9a29225240e12ac11d8be5007652c4913403b8076010e21d977c807700ec0d991d680770424037805500864864196838d008a481c96788c1123600ec912921f0e160114903823b0f7a1ec43ec85ff02ca1b5c60082e70c0a4cf4a5f945716a1015602a806f871a042402292070476443cb3292250442291a02ac1090086147490c404380de3f940229207244a12ac021805523ad010e11e806f1fca011490392cf1186248445f88730076010c07b86ed04760cb40b5808d28a6056c1cc8df522aa535c042920c847b18b4912406f80de2a8211dc23d0476011411f978d0476096e02289a504ab01c4258870e847f08ec182910f047614b4299921f244e168c28f9218847b4d1411dd77b01da3f92119c0812ddd08be553978d244a291c113c2cb0ede06da110c23123ae022c47e928b14fd08563e1843e80e720940b08072841b26140e5420b87921f3a045c08b0d7a3642045c2e50115082601f97e900b907fe00c859327ce30aa0fdc2e500320ff20fac49b00e107c604b897483d712d403840618192154c03041e7877613e427d8d8c83c3007c2af845a83970a04187800b065e0c64872413395da04ca031d45700c507261388fa483872ecc206882c838332a43548cf8837f15c4bea88630b3a312a09ec6770cf6081a015c48b02be19c2007c12901ce084c09e81d1038600ac0078abf025106de04d81b6837b12c403841b798ea2fb421180c883630dcc2108423190506964128c650dc9068e13f804c83371064026419986aa2b320cbd1e324764704162915c83230644881413186520c44834404d904200dc0268789084e07c40f9813105c2065c12586132f8a5f1c120825f05ba08fc22541978f1204c459082e1267a013401b8346826320843c4842703e2013401b813104be237c3a7865f04d6004c00f81970cde12420cbc789191d04c66ec878912922c84098936102320b9a028cc8706360144199905e82ff5ebc631404d809a05fa0c6d6832a4e3e420bfc03702fe0ecc590812882ff1e246ec8bc303f64cf40c6817f0262065c1708d78832f0b9c9f782a4831b1e24590417f82fe1e246ec80ff17865bba0bfc78924d504c63c493450c7637645908037103e232429a8131064e0d940058117036200dc7ec8fc917863f4c3da81b50fb231a20bcc179019b05fc06683311ebd05fe19783331f2105e608482ef066a3e020bac17f0e1905c601c824282a306f40844127813a3802074c1c1205100de14c86390efe14cc0b888a101d2049cc0f868b0a5e0544598834d0caa1c7c01b84b682a3196432d84432b89049e0a880190efe05d43088617024e096a0bac77f0c7205d40bc873c82ff08841d0945882f30c3429085370a6614bc14c815101d21dfc31c871f114205c49c48655069a00144a8868b0dae126c4da81790cb612dc24d82a308920dac0bf952708a229020bfc17f12ad05e6151836d0aea05fc11e886b123605e44428a3082f3303462991bf05ee48e20bac5330532) (ReplayFast.packedGroup 6 0xef205fc00105ca02fc09881430182033c93d8063141e0e5406940cf85be05140a181310456594c067821b10421a5439780f7082205ac1be816882d7237c4f283cb1b3903de000830101ee0d0c6b196c4828b050c09880bf010206e416f9653000202042b781570eb25b0402e4143817e04c40b580ed028605140b8817f01de000416f965304d62b040c2952925a20f2c2888d16830b02042b7417f85be09a20b8c27f002208ac07680010102181430886670cd22c541ae817105be065413380672d8105c605580b10cce1844131826515be590c540416b817e03b40a18145026205ac10d82df083e0c2439a87e282d704c407680bf028605140b5822b05be1a54b29834302d105ae3a7813101da02fc0a181450456086c16f841f0d2a594c397841102d20df41e683cb05b505a600082f511be1fec2ed88d706b9051601a82830055050e1f380cf8262000410d82df084e594c3fa88d7019d04c6076979700222b2409880bf01da5e5c0088aa5005a000404082e50436109c3f987f1028603040dc850315325c5c6b284f107e5050e05f80ed2f2e004455282df0da63e8a098c0ed2f2e004459040bf826203b405f8255135904c60768ab0823b0b94bde802082130b941478c0b1629040687b833523cd03de58a88d70e661a92000c00100224cf202ac0ed00aa11acb3a405581da1e8a000c56701ee252c076800105ca1a2c16f805481ef03dc99e947f104e07544a580e72e2a11f42ae85b309a20964351827881ef03b417281452f2d031ebcb8037018e3f640e48f90818f5ec40bf4093938204c40c8408d8d9e1b440f1403180622522022d67904be15ba018c185011615a43f680ed0fb632f2015c03100562a847c0403d818e0a7a018c02b26163e02015ce0b008a19ac0468fdb007a3f9c25581011f9200dc7f4802b1fc618cc3d888c3042a24847d486571f7a0b64084833512ba1c6c2ff86e90dd62a6c36e86d9006100ae2cb8045011a3f6c7f384ab02023f2401b8fe90c6e00f4705802b09663f7c21f88bf118e4a7446e884508a6042419a80f7112a04741018093028653340cb40f781ee065a049c1690316024c0dd41698d22120423f818f097a06ea078c89901ea1be4377825d0c9500ae022808d1fb63f9c25581011f9200dc7f4802b2cca114c084402b846201140468fdb007a3f9c25581011f9200dc7f48637149200ac354843f1186248432b8fbd05b2042419a978f032d00ae0468fdb1fce12ac0808fc9008a05a41188a4918ea00f40788fdf02d603bc11b95b900563f720b5c0bd05ce171c27a41699fce08c4022808d1fb600f425581011f9203c47ef86d705ca1b840b4816b149202f4ab792a50b8e0d720b5c6d7007a53fa0b4cfe704c21a7c7d48a411acd03c601b8fe91fce027472c80f10d320982078d30d298215c47f086ed087e22fc2de88dd0a1a546437b80f11f7a042419d823302d10406022816b020202345008fda811b0114118804b1fce0234524809b006e3fa408581712c160f940ec84b515ea3f8c29a87b10212264419a80591722138c6b7417180e20b940228fe7011a00dc0858fe90462292463a84b509622bd40598fe3046e2f643d88109066a36042708d6e811b011401b8fe900e218c425a84b11fc63f7c3d8819f1bb50116022977d033229440468171006a3f9c36d862b0462012cb058c7507ca000c0ec8453093612d479981ad1fbe04247f1869103865e3416581b683870e3c7f4863f0a4e3f84b61830d063a56ac7de4199811a05c401a80452efa3f9c36d82310182012cb0581d908a6066424d84b51fbe0424bc68fe30d220e3c2ef41a7833a03acaee408d806a3f9c36d8231154e0084046804482e300d47f386db05ca030417280351fce1b6c118817103325e34010417185ca08c45538020808b5df47f38fa9006a1b6c0fa81a70a6e01140b88108834f00d47d4823114921b6c0fa8fe90c561a4c35a819f923e21c449b83048333089c5244045808a177c19a8304832f14747f0416b806e3fa20a7c2e500322222001c00305ca5872001c14f00061aca0b2c0b7076d053e01b81fa81af035c8e091bd08d23efa0a6c32f06323df209fc5c708ad04160a5808b1669033e17288d311c2033c1fd8ac911cd033e07689a480eb204c0d34011802210341244011802201d205fc0ed149501d60769345064200ee9858a4a8023086c16486050492102c19f934526160c840248081029e00444f780bf2e2a53f404e803b00d21b1201dc2df25a25bec02e845d0ffe08da008c249067e107c98583212b4a004434a92d114cd004624d814f01ce09241ff840b05924d14040819926160124ad283e70452004409f80ed05be039c50e930b1f46053c164860904920ffc205833f2b4a4d142eb80810332107c190803b0a3a04142a180cf0ab2073c58f94af032e01d4be041058436262402e403b81da086c04082e5029a15044fe81050076146a09fc0ab04364d149858049045216e425b85410b0e101c02e40118156182410d82df05ca038c008848f0b725cc425b85410b0e101c3d540118156086c00884b70a82161c0828a1112d90046172802105be02042cb93c90272004407c82372d6a0e5c09f8bc4829f2544024824908164d149858321006653f410d89ef010201a402e41458ace1a2a008c2e52cda008400884e501f1)))) (q (q (ReplayFast.packedGroup 6 0x85a094c001025106160008be482ff0004b92417b800209d20b9c011191905c600088ce82d700046bc41698002106a0acc0012bad051e00887c0828b0004284414380023bb209dc011028d04d60088dd28263000441c41238002200a003c001000d04760008c2a8223000442e41098002380207cc0012e0d03de00089d681df00044ab40ed8002267a073c01102210396000928a81c70004b0540e18002141a06dc0011ced0366008867481ab004432440d380025412067c0012c6902fe0009620817b0004aee40bb80022eb2059c001256902c600080ba815f000405e40ab80020b9a054c00101c100be008802e814b00045ac408f80022dea046c01101c9020e0008b5e810300045b8407580022eea037c001171901b60008b8480d300045a3406780022d5202dc001177d00f60008bc0806700045cf402d80022dba00cc001177900460008018801f0ab40b98954800301b4019800f01da000404082e50d1610e4147860f0eea004401e802d0182056446980d50212181431d821b009a01a454c8c09174a0ffc64487270a6232dc246403da616003a016c01101da003c17280330002038c01689cb07825f343d5852d196d00b6008800f05ca1a2c3c287750c1e0004040803d162e04741ae839b02f6016c466865f04360b7c02697b307fe2cac14f802d15021b542c189b6807b01d4008806f02f6019c4e280d5001e0b943458785007a0274b8a86a30646113203ac067001e0b94034868a80df0004172800f0d16019c58c80698166271406a821b05be12cc016406781aa004400782e50d161dd41478439006e0004040805b00422c640598a9900d203bc026806709ee35ac244406787ce0b7c05982e5004200cc00085230a622f6404197b307fe334403a80f880b70044076803300b614c465b405b802203b402d806380c609dc13e901e80c7310c7af405b81da453c063800f006e1bc400882e50d161d74019832d0fd22a5425592cf11862484a29805b04e23e2c28e8f8880b73e7c28e8f9c8023003c172803301da000402d801105be019c32c97cd0ab6035433080630c3606bc0ea806f2e2a028413587e880df03b400782e50d16086c16f80670ab60354330805b002200cc031861b0a6200dc0d786592d0a5f341478001016212cc4e2973b044608e4ae682bf15ca04dc3f48bdc80c703b416f82e5001e019c2ad80d50cc212e4be6805b002200040ac849b00c612cc2988139138a002c0638a931b5e453cb3292cf21f6176445f406385ca003c03397cd00c5019e00782e50d160b7c10d805b00221e143ba8439006600dc2d789ed00ce042411b88d70c7608e4b2995cd0712029453b849b0966077430d871480cf003c172868b0eea0b7c02d89ed0b5e0044307828f00660004469835d0c36019c29881d5001601bc2dc83ff0f51019e00780110eea00cc2d787c9052e186a031c03301da3f4c23691e080b7003c172804d0d1500ce00782e50d1600cc1f38b208083571434d8a26806700cc2cb800f006e0004172868b0872234c0ac81090166181431d84b70156120c62a95c32b221e7405488d6806700cc073804080ab06fc679886319d901060078001023a0024000811d001e0b943458b1901660a3c21c80210b2e12dc020890d09065ecc09d4041801e1dd405980ef261600dc040830d024604dc16f8d9b005a2a62019c0e7001e4c2c2cb80ed006e0204172868b08720a3c3ba878501de00f44988041061a2b3409b81071b36023c54c97cd00650106007930b01da165c01e80c7229e1ec425682e50d161e143ba860f087200dc0008055126623fc02d804101562a6465c8067096e018c0468d9f0932570cac8879d0212235c30280a9847225b40f081aa811b0b942df848311cd018e007930b01da031c8a787b1095a16b42b8806280cf0b9408580091199018e055800f261603b48a785970002020425b8499070a1fa40d78a3b026a29b4bd9839503410106256800105ca010462e97b31ab9016e0d680b3008216c201ec0e7001e0b9401e868a80ab003c172868b0eba039c985859701da015401ec1a300b6272c01e405b801e197c073930b062a05ec05980af00ce016c51b4055818e0aac8a7403d81de003c172868b05be00b201ac0db220900b6007877505ca00f461393ef2ca601341e597151a2e12dcbb1858b085d003e172800f00420004040802d09ee2f7a016c02d001e000405f8ca900aa00d41f38ac916510156000800f023a289403180ab016200b4172802101da0204071856f011a1eac11b8bd32bea088c525805509125ecc0e040358abe000400780bf023a0b94010802d00d2080c03180ed040e095c09e8035015233b406797b301a632fc1cf89ac81a70044000800f017e00b4040821b05be107cbd98403024632fc62784cb073e0e2a067c1c11c7633e2054c081015102fe00782e509ee0082054d67f0b72020a034c4f71889018e0078001014100b6007800101660282007c0ed017e084400780632f2e59e40168011268a02bc6458253059252c4304898680c702fc000806301aa034a031c22b001e02fc10880af015203641448068801f02fc000800f019e018c069c0b306b9033e00780bf01da5e5c00880698422000417280b307de1fd4213400f817e0844076808124f65e5c0078011049252c407382c9048218240838c8900d2) (q (ReplayFast.packedGroup 6 0x17bc7a5939d276a01ec074802b1482033437886d7031a00bc7d58f8304863fca017c6d725c2549c4608f8f12364b7a001c079002200a43c4856f05860164247849b0dc238a43718073261604a4074981f006e000c2a085130a9e00bc10084d328ae02d49ce807b001a315409c817903c501ee07980da80f3254402cc0290dc601cc0088789025200dc9858059026202bc1708293000e0d64120811702ca003473993eb0ed5001e01486e300221e24170809502620a4c06980af0dc201cc98580792aa60674c0893eb0dc6028403d8007001a077203dc181039a09cc77440798aae0e942a3407388320042034c07d00f601a2035c12505b9012e6c496948053012c02e80291bf25f844119837139e18a4b8a80b91ac100a64a8806b2fc2012c02c8011104a0b8420c81b119024bec3728293151a1f9cb5f8029003a5d0a035cb2f00d6209497d406b80221064008832101de01ac04d8bb480d703bc0d28bb4809701c4528801105c206dc20c88250dca4becbf0806b0426114c1af804b00b2000c25a80ad286a26447a9807300f22b1c1448a8e80f301e45da812280f30554957883a80e70b8441286d7075a01e454692af176a20ea035c04b015e02ccbf084b52bea00441af817f023a03b40ec814307d20474bf0801100062094210947f0dca14ec364841907c6063c0358055176a3152035c06b1e9a055202cc0b70023016440e800300e60204340867f006e04a43ba80eb02ee039c98580d901e22cac008810b06ca0d844db869d253e0d74b2a811d031d00460738681103a0b8400840f18102016498580730eea04a401b81190012042c0cc82c7026d03ae370808182660162039c56700b301641608003104a0b840c4980717fa058410981c503a2020407580010ade09ec0968073023214cc09b811681d72ff44129807031210f413d856e80b303ac0578143023a0b04001882505c206241498119009606ac02c83e90392048c07780c7229e1ec430d40eb815e050c08e82c1104a0b840c482930232012c1f485330382048c1ce979702160662040c105041e2cd44f3813b086d016625a80ae807750d408e402dad7600b426b8080801f15d49214001835e00ec7e5814b0016000461180f6800300ec7e58fd700021a4407840018002003c02c81471efe00ec7e58fd71faa1b6c075862501fe1ac448f8871129e03de2998fd881d709fc0f6405980763f2c02c93451efd0166118803b1f96052c01b8fd918463f5c316800f0002067c0d5800b05e606b401c83c701d5003e00781290015003e01d8fcb0a6601647bf8039021e3f5c3188fa7029603fc7ec82f31846003a02ccfa70002052c02c8c232b4a3f6202cc03b1f9603c4000803b1f96016407b824f1fb103de7eb869301fe18b435886db26163f5202cc14b1fa603fc01d8fcb12324a74a5d857301d500060a58fd300763f2c7eb802b0f6e059c7e781d71fb218b402c80011f4e0abc38480eb8a3e3f4202cc1d71fb200ec7e58fd702ce3f3c0a58fd300563dfc20282b1001620d42948fd08003052c0eb87d902ce3f4c7eb802b0f6e06bc0f5809b01ee03e44c88f530582016400088e7293603ac9ef82cb285a028a0f5c03b1f96190c0eb824104a1075e01d8fcb1fae059c7e7814b1fa600ac31f81d7001610141648f7e83af00ec29f8fca835f00ec29a8fca82cf00ec0de8fca829700ec0f58fca828f00ec9a28fca81ff00ec7e58fd7094203c60de8fce80773f5c094843b00763dfc07f82b1035e00ac13f80ff035e3dfc158802b052e31d404d829d00163f2c317842b02323e5c52580370b5e3f6417992cf0aea22fc07886832a763eea07fcf7f149600dc7ec8fcb001612acb324045828e056402281471bf101160a381d706ba1b2c0b380ff008a07f411c84d281ff075c07f82190296022c0c3416783ae051c0b341d782b2051e0b4933d0aba062410f882703ae062a07fc1470eb2055c968967901fe086c413821f267a08241a082db039e0f2c627421b82b2051c0b39678828f08740c4835d0d9608842b7821b028d088610e818906c614d40b38118843b0dd40ac421b97a608649fd93850fe60894380824d084d059e41282e106ba059c6eb406d80da13ec6af41a9a83e1a2a0a7c1a9029e086c0ac414f8e5e5ba40a7421b8e5e0aa20a7c14f052903f661980fc81c7038cb0442098fe208220b6c7ff078504be097816c842f324446c40118cbe004210ac9b9026d08463ad80c884131fec1c34155992a029205cc15508a9015e05c8056831f000c57b4169831202aa028c12f031d010e1ee804300a1006e097801a80cf05a427b806681bf2f4cb22855301be4b420e7c41f0405070e19681ce8317070c0c5420385a6054a0ffc55300b907ee5f880bc80cf13e403341f588ee3c7c196902883cf14bc80941e38dae40547c582431f65073651f84ab0942456a0d3cb490ae9049609289dc81d307341b680e880df13bc276806e800300040d341e1800258720eec0011a550576000815c83b300040ff41c980022122093c001024d05d60008174838700045d5411b8002046a043c001010d07060009402837f00040f341bb80020aea0d5c00107c9068e00083a6822f000408b41a180021f320aac00102a9067e00095a680230044373419980020b8a0cbc01113b5064600083be831f004424e418b8002) (ReplayFast.packedGroup 6 0x2fc4a2b82bd04c6265409a8adb1796015200bc38d016a084c144801700a2515cc06810480af0e34094811b008e04a408d841f083a016c16882d30006009425884b30a82161c044855100ae01fa017c38d00b60b441698025025200dc08d841d083e00bc023c38d0816005a017c65f000612c4259809d023a1504a5380a528ae22ea012c70300b60b4c1688025005e108c04e80af026226740358071164500be012805b05a2011c38194b1146e3c8c05781290006005c520821302a20d6c0b184410ef20032012c09700b60b441698047006e1c0cad28419083e124c79180d3015e06f4094800316660384205840f171e004400b8b3101660e2c0008a530c3639ec01280b9095e003403b802e812f025c02387030f062f5c01b8f2301a602bc0de812900062e3cc068011002e0004529846f0715025e6d18047812e011a052c587093e02241c086fe812f027402480b0808f02740578131037a025c0368645008e1064211899d00b6271c59182d3032e01c672c82b4808f02740588047023602bc2058070812f02740588047026202bc06980a5064601340cd8096814b02740588047015e034c3818695015600441bd809d0162011c06980e108320292055d80d015d02961868137060e1bd417d4097883e102c0088153026d015e02b85b328fd015e055848300f900d60938f2f0491009607f86790171005e03880350426000c02b8b8f295a041c081801704be0b4402d401780e24a3c5988057042600d40018b8f020e034c0128017295a00cc3dc96551d662b5c35e805080af00d40ea947f002204a401a8071012e4a3c5988521006e07141098033015601f405a965502e60174044805718fd025e2b387710ad602ac05a80ad15be00341c880ee80e3092401a81d5002200cc09480031af604da033c807139900d6109812900060924008811b041a14bca1540038252000c1648049049218141ff8525006a047407c810901da09b41f180970ff60b7402d4035800609241ff832100921ab4c0387f10ba2038a001c05b006a000c0ce86ad0ba2019c95285bd3021019e00186ad0ba202ea001c071015e000c9f08009006a019c08c92a5096651fc07b80cd2f56022c7a64071815e000c95284b328fe02a2033c04d00d9000e0338071023a608c01a936300125e5c2108423139e02945da8002814b048c1ed897c80e3002401a803328ae000c025c0710102012a038c071023500d601983e70802100c1ff81430022106400480350e1600dc06380df00b6107c05280e9032a0f2423040e9883e1074074838500cd03a61e7822508cd0296010811d015e115c0528caf1016081465387a700ba4f844e740df80b60ffc00880e908c2037c93d40e987fe073a06fc3ff17a6073c96840c787fe10040048035006e1064008814300665e5c02d841d083e073c169849308c219a493d806381be608a01ac03307fe004420c805b0802100c10a8143083e04dc1018385057202bc24d811d05e6018c06380e914a600d49678335117e431443984631eb220149b1910081d311dc0fa832d08de118c89893632241031e179800b08ee07d4237846301fa4d8c815406388320ffc00882f300c6056c06d40638802030401980e907fe004420c805b080608540a1841f026e080c1c282b9015e126c063800b00c6328c1b88bd4818f00cc1dc8101018e02946518bd509ce2aaa080c6f1065a0cd4080910321a64b843498193117d048e166805a82370c9c1b280108233100c3ce81e12651045e2e384be8223171c29b86ac816700449a88537012501be61b8291185d00360378951001901be0578bb100190046059947f0b8601bc008410f870a016a043c67d010d03f6819832d226102f6259947e814f02fca3f4083814e32e2038c03700b9019e01084fb09c2020a019c071096a51fc03e84b1254a016a00cc06707f6006200dc0bd0cfa03f200cc01909f213ec00d4019806613dc00c407589f613dc03a4087827a0082001c003010d01be001806e8217000c0fd4105800605d2010c003004103fe00181e481fb000c63640f78006046a060c003018103c600180fc81df000c0df40eb8006068a073c0030469039600181a081b3000c2fa40cd8006064205ec003198d02ee001818a8173000c5d940b780061d42059c00302d5019e00180668157000c0ac40a980060512050c003051d0256001860e8117000c07240818006552203ec003017901ee0018c5c80f3000c05d407380064d52036c0030d15016e00180aa80b3000c60840538006366201ec003179d00ee001805a8067000c01e402f800600ca016c0031bd900a60018c348037000c6f74011800601b2006c15d0007000c08895fb0006252400d808a80130a84afd809903e1001e50a80528007004401480370f12000c00494b70216085c28f81652a5202dcb2b4003805204a40088789006e4c2c03986e10dc6000c01780b705c2108404a804f001a001c1d2811703322904a1a802c800f003401480110f12108405b802f00e6384c094803702ca090402980070ba2077a006c0290dc60044039930b0f120b8404a80b7000602bc4a880ef00f60032017c003005200443c481f3005e06a404b81fd05c202a401d817a805f000c04b807302520d740b782e1023a02a2001c011016e016424d8073002200a401b930b0f12607c09480030966))) (q (ReplayFast.packedGroup 6 0xfb480d803d02220162007c06d000e252400480f1052240640018bf70d4e19cc06285c32025002e00185028013000c06d4007819a000e02d80070eba01b4001841903660064190804e8007000c1ba80088007004c0048291005e107420f80070eba000c0058ee3166215a44a485330022001c3ae806d0aba003c1058a0b13d20092007c0650329002e0018013001200bc003875d00da0ffc20586bd0a6602bc08e80bd254a002c51781948017001c3ae806d005e107c0048291002614cc00b97970042010404289a90d5206ea001c013005e001c00e875d00da000c00786bd0066002a007c47701f9002e0098017000e1d740369797001200bc008840b00420074057849b017a4a9400586a9001e44ba005c021052213846744003802600bc003801d0eba01b400b8ddd23fa440400591ff0d7a000c019935b03da0cd40d391e2802700240178f3d2b4a4d1401880070eba01b400b8a4b00ba007c00883ff067e0e0c4e4855d143d002600b8023005e107420f80070eba00242b7802d000e1d74036934500260f4c0ff8cb88027155402e4009859a00bc20e841f000e1d740368009005a4d14ad28f3d26f2061c15e92970292006c00a83ff07a200440098629004900569a280070eba01b41768027002a4e42016c0070eba01b4004802c805f001c3ae806d267a006400b8023870a01f200ec75d010d006600e8009059a005c10c801907561ff4bb687f68033007400482cf059a001c3ae80190306108c1d8817d02be0434008802306b2124c2b4821101cd008e00893452876010a00cc01d059a008c00c8219025e000c02484410235008e00e8219059a092409780031bc6012200ec0070eba00bc2b78017059a00740119679268a002452589f500330b3c164809b0006165400c4023800a1084011402f803a4cf400288d104a200543038003054d008e00b8a73076d0076019809b059a002400e8453059e001c3ae801708461084001802f00820a9c3e387f900460e947398ee3052215ba011c4230926001c3ae821100950076003875d002e4cf42b796790252000cae280490236110430b821302860c2a004c969059a00244ba8948801307dc0f78009036600c400b804901460e243f984268013288ca2782cf059a005c4a4841f12ea01841e780e500a9001e0948033000e1af40044007803a00dc0118007001210642b3802d802e5e5c0544023803a5694004401d801210640038567002e007401183ff005a220c090805b012a0054a9982a7021500b6011800907fe107400e8419002e00ec01696791aea001c2b3807d002e0392016c009083200d401183ff003a107401f81fd005900fe003801d001210643ba8035083a20842b380dd0216016a01dc009083200d4003802307fe107400e801703ee07e412f802d81423222011c007003a002420e88210496106400881370416005c2b3810f00f90076004841d0832001c410898f02821e2c34a8749003a00d415f8a8300b9007e0e18b1e803b00c40038009083220843c5874b02821a9402d801307fe009c00e801f29ca006600b8607048e04aa009c03100222344009845b00ce008a004c007001200c400c8081000a4d14acc929100222344128869510ce010a00cc009268a00240188007009a2f0c2b3814f00325df2004c007005a06cc5e18008805b001c019804d0252000c4c995c50efa027c0e9802e804b2734011831301ad006e19f83c92931001e103803f0076108c20c84210102005c02d802d00d200ac1908025176a0ac416781230252000c7af8f8d000e1f1c09e814d00a600441f88739003500b62b4802c807f06cc01dc02d00b64cf4413801700f2515c95281db070a154c041402d80ea00b427c803a804b005cbd38081229d005e00b8025007e00cc02881290006106416a805701a602bc05f8b8f251e102c02380110c36128c049852115c2029c03d817109fa01ca02bc03f0066005c06840558ad201f2028c003283200fc0128e4d006e013e019899280930d6c0e58010807f009402d808b0252000c16982d1005e106420f841d006a05b406481070406155c1be82f9038a14ec01f817f0b121f9201fc9f7019d00d61b08137002100be08d84230842001a012c01705920c8498594b100b6181416982d1004a084c10f8219084a047439f826d005e4a7c2b798230e3900be0128213015e4d1400b84b6804b0b24302805b296209249858049030a4d1400b8025005e00d40e380ec806b0b4404480c30dfe055c34a8336805f016c16882d305921814a5882490092061442f8131017e266c13682f90481009625b80b1015e02647974017804a005c9a2805b05a60b4404e84b3030a01241648127006a181c10982890829005e012809d002e017cafd803f2b46016c107813b01aa0b440444017804a12c43818017005e0154079402f802e11c4017401780b60b441698025096651fc04e81290e06290420c841d083e000400b8143023a013c01b981905e600441b082f906fe1f942c580c8809f009402d84b328fe1c0c52084190002107c20e82d300ae124c0284007809e001c00840558e06009402d82d105a6000c259947f096204a420c841d083e2754028803701f6150459980ca80a301f42428bf128ae098c046968b00c500be0178025013a016c259947f05a21c0c00b860b0252015c03e8483090a) (q (ReplayFast.packedGroup 3 0x141a68353067a40647c6802b1ee63f0c318803901ea091443788430072047c0da81e68013252400385eb00da0044005800900021064015800f0026007480c8017203614bc00a87b72025005e20c802b06620c847c64015a032004429b85330a5e3dcc7f890130226045404884af11f5004e00489490016000420c80070522000c6a68949005600441fc83ed002604f405b811700a5004e00883f9129201b400190190f6e04fc809400f801225240058001083200ac00380110bd601b40789019001e01bc3d983f907da406c5e881111825003e07880091292002c000841900560044003829100da003c014871307f2) (ReplayFast.packedGroup 2 0x180010ace0332000c0010ad2001a000c00301b6000c00080c109f6023a000c01d00da252400580012032001480d8009000e0a440018419074a00ac3d980ea8017001c1c68003037225440224005800e0024002800d071a000c1d08169267a589c0f481db01b1001600e8009061a252403680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38537 : (runProg 6 (evenMask 217) (s38537,get4 s38537 0) p38537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),Z6855,(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4184,(R Z7687 u118 118),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 Z1529 96),Z4974,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2519 49),Z5963,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨Z178,Z3521,Z7119,Z178⟩,⟨Z986,Z4354,Z986,Z986⟩,⟨Z1896,Z5168,Z1896,Z1896⟩,⟨Z2684,Z6244,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7235,(R u65 Z441 65)⟩,⟨Z1265,Z4628,Z1265,Z1265⟩,⟨Z2083,(R Z5327 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z609 108),Z3992,Z7431,(R u108 Z609 108)⟩,⟨Z1387,Z4804,Z1387,Z1387⟩,⟨Z2330,Z5585,Z2330,Z2330⟩,⟨Z3112,Z6753,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u96 Z3297 96) 127),Z7038,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4234 u84 84),(R Z7728 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5032,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2540 113),Z6019,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,Z7141,(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z4402,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1927 40),(R (R Z5199 u84 84) u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2745 113),Z6311,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3823,Z7264,(R Z485 u42 42)⟩,⟨Z1298,Z4700,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5354 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2991 u42 42),(R Z6596 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z656 79),Z4044,(R Z7459 u118 118),(R u79 Z656 79)⟩,⟨Z1414,Z4874,Z1414,Z1414⟩,⟨Z2357,Z5793,Z2357,Z2357⟩,⟨(R u127 Z3163 127),Z6776,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,Z7058,(R u65 Z63 65)⟩,⟨Z887,(R Z4266 u86 86),(R Z7764 u118 118),Z887⟩,⟨(R u106 Z1755 106),(R Z5064 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2576 113),Z6140,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3635,Z7173,(R (R u70 Z299 70) u86 86)⟩,⟨Z1148,Z4456,Z1148,Z1148⟩,⟨Z1989,(R Z5232 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6440,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3863,Z7331,(R u15 Z518 15)⟩,⟨Z1320,Z4743,Z1320,Z1320⟩,⟨(R u106 Z2187 106),(R Z5411 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3024 63),(R Z6668 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z697 u6 6),Z4076,Z7594,(R Z697 u6 6)⟩,⟨Z1465,Z4902,Z1465,Z1465⟩,⟨Z2384,Z5823,Z2384,Z2384⟩,⟨Z3202,Z6809,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7098,(R u65 Z118 65)⟩,⟨Z941,(R Z4309 u86 86),Z7850,Z941⟩,⟨(R u36 Z1821 36),Z5106,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2632 113),Z6192,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z349,Z3701,(R Z7200 u118 118),Z349⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4508,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5284 u84 84),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u88 Z2892 88),Z6496,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z577,Z3886,Z7367,Z577⟩,⟨Z1338,(R Z4779 u84 84),Z1338,Z1338⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5557,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3086,Z6732,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),Z4132,Z7648,(R u15 Z732 15)⟩,⟨(R Z1496 u95 95),(R Z4934 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5859,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6833,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3265 63),Z6862,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4192 u84 84) u86 86),(R Z7695 u118 118),(R u15 Z763 15)⟩,⟨Z1536,Z4987,Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z5984,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3528,Z7125,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z996 u24 24),Z4364,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1905,Z5184,Z1905,Z1905⟩,⟨(R (R Z2697 u84 84) u100 100),Z6256,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7240,(R u65 Z450 65)⟩,⟨Z1286,Z4638,Z1286,Z1286⟩,⟨(R Z2105 u42 42),(R Z5334 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,(R Z6563 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z618,Z4000,Z7440,Z618⟩,⟨(R Z1392 u95 95),Z4820,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2340,Z5639,Z2340,Z2340⟩,⟨(R u108 Z3117 108),Z6758,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7043,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4242 u84 84),(R Z7732 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1659,Z5047,Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6027,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3578,Z7149,(R u70 Z275 70)⟩,⟨Z1075,Z4410,Z1075,Z1075⟩,⟨(R u40 Z1935 40),(R (R Z5204 u84 84) u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2768,Z6336,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z492 106),Z3829,Z7287,(R u106 Z492 106)⟩,⟨Z1302,Z4710,Z1302,Z1302⟩,⟨(R u106 Z2171 106),(R Z5385 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),Z6616,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z660 79),Z4052,Z7567,(R u79 Z660 79)⟩,⟨Z1424,Z4879,Z1424,Z1424⟩,⟨Z2364,Z5803,Z2364,Z2364⟩,⟨Z3175,Z6782,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3433,Z7071,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4282 u86 86),Z7772,(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1770 36),(R Z5071 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2595 49),Z6156,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3661,Z7178,(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z4468,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,(R Z5244 u84 84),Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6456,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3873,Z7335,(R u79 Z543 79)⟩,⟨Z1325,Z4750,Z1325,Z1325⟩,⟨(R Z2211 u44 44),(R Z5415 u86 86),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3045 127),Z6692,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z707,Z4098,Z7604,Z707⟩,⟨Z1478,Z4912,Z1478,Z1478⟩,⟨Z2388,Z5831,Z2388,Z2388⟩,⟨Z3213,Z6818,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R Z7105 u118 118),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),Z4314,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1828 36),Z5114,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2636 113),Z6200,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3716,Z7217,(R u88 Z385 88)⟩,⟨Z1235,Z4590,Z1235,Z1235⟩,⟨(R u40 Z2040 40),(R Z5291 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2914 49),Z6519,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3922,Z7392,(R Z590 u44 44)⟩,⟨Z1343,(R Z4783 u84 84),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5562,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3095 u44 44),Z6737,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z737 15),Z4140,Z7656,(R u15 Z737 15)⟩,⟨Z1505,(R Z4939 u86 86),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5867,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),Z6838,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3270 63),Z6873,(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4200 u84 84),Z7709,(R u79 Z786 79)⟩,⟨(R Z1551 u86 86),Z4999,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3538,Z7129,(R u1 Z206 1)⟩,⟨Z1027,Z4372,Z1027,Z1027⟩,⟨Z1918,Z5188,Z1918,Z1918⟩,⟨(R u49 Z2706 49),Z6283,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z460,Z3769,(R Z7246 u118 118),Z460⟩,⟨Z1290,Z4678,Z1290,Z1290⟩,⟨(R u106 Z2110 106),(R Z5338 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2976,Z6571,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z631 15),Z4018,Z7444,(R u15 Z631 15)⟩,⟨Z1397,Z4825,Z1397,Z1397⟩,⟨Z2344,Z5652,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6763,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z7049,Z35⟩,⟨Z864,(R Z4250 u84 84),(R Z7739 u118 118),Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5053,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6112,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3591,Z7160,(R u70 Z286 70)⟩,⟨Z1094,Z4422,Z1094,Z1094⟩,⟨(R u70 Z1957 70),(R Z5214 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2774,Z6408,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z500 106),Z3847,Z7291,(R u106 Z500 106)⟩,⟨Z1306,Z4720,Z1306,Z1306⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5389 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6624 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z678,(R Z4060 u86 86),Z7577,Z678⟩,⟨(R u96 Z1432 96),Z4889,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2374 u42 42),Z5808,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3194,Z6787,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z7076,Z88⟩,⟨(R Z915 u86 86),(R Z4294 u86 86),Z7795,(R Z915 u86 86)⟩,⟨Z1809,(R Z5080 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2606 49),(R Z6164 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3668,Z7187,(R u79 Z331 79)⟩,⟨(R u88 Z1161 88),Z4484,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R Z5253 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6472,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3877,Z7342,(R u79 Z551 79)⟩,⟨Z1329,Z4763,Z1329,Z1329⟩,⟨(R u108 Z2219 108),Z5429,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6700,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4112,Z7629,(R u70 Z714 70)⟩,⟨Z1482,Z4919,Z1482,Z1482⟩,⟨(R u106 Z2392 106),Z5835,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3224 u118 118),Z6823,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3496,Z7109,(R u36 Z150 36)⟩,⟨Z972,Z4322,Z972,Z972⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5157,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u36 Z2655 36),Z6219,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z406,Z3733,(R Z7225 u118 118),Z406⟩,⟨Z1241,Z4605,Z1241,Z1241⟩,⟨(R u40 Z2044 40),(R Z5305 u84 84),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u49 Z2926 49),(R Z6528 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u108 Z600 108),Z3976,Z7412,(R u108 Z600 108)⟩,⟨Z1366,(R Z4791 u86 86),Z1366,Z1366⟩,⟨Z2295,Z5573,Z2295,Z2295⟩,⟨(R u108 Z3100 108),Z6744,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4160,(R Z7665 u118 118),(R u79 Z743 79)⟩,⟨Z1509,(R Z4948 u86 86),Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z5871,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),Z6845,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3293 127),(R Z6881 u118 118),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4218 u84 84),Z7720,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5025,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2535 113),Z6007,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3553,(R Z7135 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1038,Z4388,Z1038,Z1038⟩,⟨Z1923,Z5192,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6300,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3810,Z7254,(R Z481 u42 42)⟩,⟨Z1294,Z4691,Z1294,Z1294⟩,⟨Z2125,(R Z5348 u86 86),Z2125,Z2125⟩,⟨Z2987,Z6588,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z645 79),Z4034,Z7450,(R u79 Z645 79)⟩,⟨Z1404,Z4868,Z1404,Z1404⟩,⟨Z2350,Z5705,Z2350,Z2350⟩,⟨(R u127 Z3152 127),Z6768,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,Z7053,(R u1 Z43 1)⟩,⟨Z878,(R Z4258 u86 86),Z7755,Z878⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6128,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3598,Z7169,(R u70 Z295 70)⟩,⟨Z1129,Z4448,Z1129,Z1129⟩,⟨Z1977,(R Z5223 u84 84),Z1977,Z1977⟩,⟨Z2778,Z6420,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z505 106),Z3858,Z7304,(R u106 Z505 106)⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R Z5404 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3010 106),Z6660,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z693 u6 6),Z4068,(R Z7586 u118 118),(R Z693 u6 6)⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨(R u106 Z2379 106),Z5813,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3198,Z6792,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z7081,(R u1 Z104 1)⟩,⟨Z924,(R Z4302 u86 86),(R Z7817 u118 118),Z924⟩,⟨(R Z1814 u100 100),(R Z5085 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2621 113),Z6175,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3692,Z7194,(R u79 Z341 79)⟩,⟨Z1171,Z4498,Z1171,Z1171⟩,⟨(R u40 Z2032 40),(R Z5280 u84 84),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2862 40),(R Z6487 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z562,Z3881,Z7352,Z562⟩,⟨Z1334,(R (R Z4768 u84 84) u86 86),Z1334,Z1334⟩,⟨Z2235,Z5551,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6708,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4124 u84 84),(R Z7641 u118 118),(R u15 Z726 15)⟩,⟨Z1492,(R Z4924 u84 84),Z1492,Z1492⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,⟨(R Z3228 u118 118),Z6828,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3508,Z7115,(R u36 Z159 36)⟩,⟨Z979,Z4338,Z979,Z979⟩,⟨Z1880,Z5162,Z1880,Z1880⟩,⟨Z2665,(R Z6228 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z426 1),Z3743,Z7229,(R u1 Z426 1)⟩,⟨Z1259,Z4612,Z1259,Z1259⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5309 u84 84),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u113 Z2943 113),Z6539,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z605,(R Z3984 u84 84),Z7424,Z605⟩,⟨Z1375,(R Z4796 u86 86),Z1375,Z1375⟩,⟨Z2318,Z5581,Z2318,Z2318⟩,⟨Z3108,Z6748,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z748 79),Z4176,(R Z7683 u118 118),(R u79 Z748 79)⟩,⟨Z1519,Z4957,Z1519,Z1519⟩,⟨(R u49 Z2512 49),Z5922,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3253 127),Z6850,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3260 127),Z6857,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4186,Z7688,(R u15 Z759 15)⟩,⟨(R u96 Z1530 96),Z4975,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2524 49),Z5964,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3524,Z7120,(R Z188 u84 84)⟩,⟨Z990,Z4356,Z990,Z990⟩,⟨Z1899,Z5169,Z1899,Z1899⟩,⟨(R Z2694 u100 100),Z6248,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R Z7236 u118 118),(R u65 Z446 65)⟩,⟨Z1282,Z4632,Z1282,Z1282⟩,⟨Z2095,(R Z5328 u86 86),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6556,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z610 108),Z3994,(R Z7432 u118 118),(R u108 Z610 108)⟩,⟨(R Z1388 u95 95),Z4813,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2331,Z5586,Z2331,Z2331⟩,⟨(R u108 Z3113 108),Z6754,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),Z7040,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4236 u84 84),Z7729,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5033,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2541,Z6020,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3572,Z7142,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z4404,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,(R (R Z5200 u84 84) u86 86),Z1929,Z1929⟩,⟨Z2756,Z6312,Z2756,Z2756⟩⟩,⟨⟨Z486,Z3826,(R Z7270 u118 118),Z486⟩,⟨Z1299,Z4704,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5359 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2992,Z6599,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z657 79),Z4046,Z7483,(R u79 Z657 79)⟩,⟨(R Z1416 u32 32),Z4875,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2358,Z5794,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6777 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,Z7067,(R u65 Z64 65)⟩,⟨Z888,(R Z4268 u86 86),(R Z7766 u118 118),Z888⟩,⟨(R u106 Z1756 106),(R Z5068 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2577 113),Z6148,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z300,Z3637,Z7175,Z300⟩,⟨(R Z1150 u24 24),Z4458,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1990,(R Z5233 u84 84),Z1990,Z1990⟩,⟨(R u63 Z2821 63),(R Z6444 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z519 15),Z3864,Z7332,(R u15 Z519 15)⟩,⟨Z1321,Z4747,Z1321,Z1321⟩,⟨Z2189,(R Z5412 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4086,(R Z7595 u118 118),(R u70 Z702 70)⟩,⟨Z1468,Z4903,Z1468,Z1468⟩,⟨(R u106 Z2385 106),Z5824,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3203,Z6815,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7099,(R u65 Z126 65)⟩,⟨Z961,(R Z4310 u86 86),(R Z7851 u118 118),Z961⟩,⟨(R u36 Z1822 36),Z5110,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),Z6195,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z353,Z3703,Z7201,Z353⟩,⟨(R u88 Z1218 88),Z4510,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5287 u84 84),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u88 Z2903 88),Z6500,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z579,Z3902,Z7369,Z579⟩,⟨Z1339,(R Z4780 u84 84),Z1339,Z1339⟩,⟨(R u108 Z2275 108),Z5558,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3092 u44 44),Z6733,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4134,Z7649,(R u15 Z734 15)⟩,⟨(R Z1497 u95 95),(R Z4935 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5863,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z6835,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3266 63),Z6870,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4194 u84 84),Z7696,(R u15 Z765 15)⟩,⟨(R u96 Z1538 96),Z4989,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2528 113),Z5985,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3531,(R Z7126 u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z1023,Z4366,Z1023,Z1023⟩,⟨Z1906,Z5185,Z1906,Z1906⟩,⟨(R (R Z2698 u84 84) u100 100),Z6260,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7242,(R u65 Z452 65)⟩,⟨Z1287,Z4644,Z1287,Z1287⟩,⟨(R Z2107 u42 42),(R Z5335 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R Z6564 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z620 15),Z4002,Z7441,(R u15 Z620 15)⟩,⟨(R Z1393 u95 95),Z4822,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2341,Z5643,Z2341,Z2341⟩,⟨Z3119,Z6760,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z7044,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4244 u84 84),Z7733,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6028,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3579,(R Z7150 u118 118),(R u70 Z277 70)⟩,⟨Z1081,Z4412,Z1081,Z1081⟩,⟨(R u40 Z1936 40),(R (R Z5205 u84 84) u86 86),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2769,Z6339,Z2769,Z2769⟩⟩,⟨⟨(R u106 Z495 106),Z3830,(R Z7288 u118 118),(R u106 Z495 106)⟩,⟨Z1303,Z4712,Z1303,Z1303⟩,⟨(R u106 Z2172 106),(R Z5386 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),Z6619,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z669,(R Z4054 u84 84),Z7574,Z669⟩,⟨(R u96 Z1426 96),Z4880,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2368,Z5804,Z2368,Z2368⟩,⟨Z3177,Z6783,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,Z7072,(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4284 u86 86),Z7784,(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1773 36),(R Z5072 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2596 49),Z6159,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3663,Z7184,(R u15 Z318 15)⟩,⟨(R u88 Z1156 88),Z4478,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R Z5245 u84 84),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3874,Z7339,(R u79 Z544 79)⟩,⟨Z1326,(R Z4751 u84 84),Z1326,Z1326⟩,⟨(R Z2212 u44 44),(R Z5416 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6695 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4100,Z7611,(R u70 Z708 70)⟩,⟨Z1479,Z4916,Z1479,Z1479⟩,⟨Z2389,Z5832,Z2389,Z2389⟩,⟨Z3215,Z6819,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7106,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z4316,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5118,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2647,Z6204,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z390 70),Z3719,Z7218,(R u70 Z390 70)⟩,⟨Z1236,Z4592,Z1236,Z1236⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5299 u84 84),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u49 Z2917 49),Z6520,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z593,Z3942,(R Z7395 u118 118),Z593⟩,⟨Z1355,(R Z4785 u86 86),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5563,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3096 u44 44),Z6738,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z738 15),Z4142,Z7657,(R u15 Z738 15)⟩,⟨Z1506,(R Z4943 u86 86),Z1506,Z1506⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨(R u63 Z3242 63),Z6839,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),Z6878,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4202 u84 84),(R Z7710 u118 118),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5000,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z5995,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3540,Z7131,(R u1 Z207 1)⟩,⟨Z1031,Z4374,Z1031,Z1031⟩,⟨Z1919,Z5189,Z1919,Z1919⟩,⟨(R u49 Z2707 49),Z6284,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z471,Z3771,Z7247,Z471⟩,⟨Z1291,Z4680,Z1291,Z1291⟩,⟨(R u106 Z2113 106),(R Z5339 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2978,Z6579,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z632 15),Z4020,Z7445,(R u15 Z632 15)⟩,⟨Z1398,Z4834,Z1398,Z1398⟩,⟨Z2345,Z5676,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z7050,(R u1 Z37 1)⟩,⟨Z875,(R Z4252 u84 84),Z7740,Z875⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5054,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6120,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u70 Z288 70),Z3593,(R Z7161 u118 118),(R u70 Z288 70)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4436,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u70 Z1959 70),(R Z5218 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2775,Z6411,Z2775,Z2775⟩⟩,⟨⟨(R u106 Z501 106),Z3848,(R Z7292 u118 118),(R u106 Z501 106)⟩,⟨Z1307,Z4724,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5393 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3006,Z6627,Z3006,Z3006⟩⟩,⟨⟨Z684,Z4062,Z7578,Z684⟩,⟨(R u96 Z1433 96),Z4890,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2375 106),Z5810,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3195,Z6789,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,Z7078,(R u1 Z89 1)⟩,⟨Z917,(R Z4296 u86 86),(R Z7796 u118 118),Z917⟩,⟨Z1810,(R Z5082 u86 86),Z1810,Z1810⟩,⟨(R u49 Z2607 49),Z6167,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3670,Z7190,(R u79 Z334 79)⟩,⟨(R u88 Z1162 88),Z4490,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R Z5254 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),Z6479,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,Z7349,(R u79 Z555 79)⟩,⟨Z1330,Z4764,Z1330,Z1330⟩,⟨(R u108 Z2223 108),Z5478,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),(R Z6703 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4116,Z7631,(R u70 Z715 70)⟩,⟨Z1483,Z4920,Z1483,Z1483⟩,⟨(R u106 Z2393 106),Z5836,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3225 u118 118),Z6825,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z155,Z3498,Z7110,Z155⟩,⟨Z973,Z4324,Z973,Z973⟩,⟨Z1871,Z5159,Z1871,Z1871⟩,⟨Z2656,Z6220,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3737,Z7226,(R u1 Z411 1)⟩,⟨Z1242,Z4606,Z1242,Z1242⟩,⟨(R u40 Z2045 40),(R Z5306 u84 84),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2930 49),Z6532,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u108 Z601 108),Z3978,(R Z7421 u118 118),(R u108 Z601 108)⟩,⟨Z1369,(R Z4793 u86 86),Z1369,Z1369⟩,⟨Z2300,Z5577,Z2300,Z2300⟩,⟨Z3101,Z6745,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z744 79),Z4168,Z7666,(R u79 Z744 79)⟩,⟨Z1510,(R Z4949 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6846 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3294 96) 127),Z6882,(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4222 u84 84),(R Z7721 u118 118),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1645 96),Z5026,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2536 113),Z6008,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3557,Z7136,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1045,Z4392,Z1045,Z1045⟩,⟨Z1924,(R (R Z5194 u84 84) u86 86),Z1924,Z1924⟩,⟨(R u113 Z2739 113),Z6303,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3813,(R Z7255 u118 118),(R Z482 u42 42)⟩,⟨Z1295,Z4692,Z1295,Z1295⟩,⟨Z2135,(R Z5349 u86 86),Z2135,Z2135⟩,⟨(R Z2988 u42 42),Z6591,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z646 79),Z4036,(R Z7451 u118 118),(R u79 Z646 79)⟩,⟨Z1408,Z4871,Z1408,Z1408⟩,⟨Z2351,Z5790,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6769,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z7055,(R u1 Z44 1)⟩,⟨Z879,(R Z4260 u86 86),Z7756,Z879⟩,⟨Z1712,(R Z5059 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6131,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3613,(R Z7170 u118 118),(R (R u70 Z296 70) u86 86)⟩,⟨Z1141,Z4450,Z1141,Z1141⟩,⟨(R u40 Z1978 40),(R Z5226 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨Z506,Z3860,(R Z7305 u118 118),Z506⟩,⟨Z1317,(R Z4735 u86 86),Z1317,Z1317⟩,⟨(R u106 Z2180 106),(R Z5405 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3011 106),Z6663,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z694,Z4070,Z7587,Z694⟩,⟨Z1452,Z4899,Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z5814,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3199,Z6806,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7095,(R u65 Z115 65)⟩,⟨Z925,(R Z4304 u86 86),(R Z7840 u118 118),Z925⟩,⟨(R Z1815 u100 100),(R Z5086 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2622 113),Z6176,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3694,Z7196,(R u79 Z343 79)⟩,⟨Z1174,Z4500,Z1174,Z1174⟩,⟨(R u40 Z2033 40),(R Z5281 u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2871 40),(R Z6488 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z565,Z3882,Z7354,Z565⟩,⟨Z1335,(R Z4770 u84 84),Z1335,Z1335⟩,⟨Z2241,Z5554,Z2241,Z2241⟩,⟨Z3068,(R Z6711 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),(R Z4126 u86 86),Z7642,(R u15 Z728 15)⟩,⟨Z1493,(R Z4928 u84 84),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5855,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u118 118),Z6829,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3512,(R Z7116 u118 118),(R u36 Z160 36)⟩,⟨Z980,Z4346,Z980,Z980⟩,⟨Z1891,Z5163,Z1891,Z1891⟩,⟨(R u36 Z2666 36),Z6231,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3745,Z7230,(R u65 Z434 65)⟩,⟨Z1260,Z4616,Z1260,Z1260⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5310 u84 84),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3986 u86 86),Z7425,(R u108 Z606 108)⟩,⟨Z1376,(R Z4797 u86 86),Z1376,Z1376⟩,⟨Z2319,Z5582,Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6749,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4178,Z7684,(R u79 Z750 79)⟩,⟨Z1520,Z4962,Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z5942,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6852,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3263 u95 95) 127),Z6859,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4188,Z7693,(R u15 Z760 15)⟩,⟨Z1532,Z4978,Z1532,Z1532⟩,⟨(R u113 Z2525 113),Z5968,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3525,Z7122,(R Z189 u100 100)⟩,⟨(R Z992 u24 24),Z4358,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1900,Z5179,Z1900,Z1900⟩,⟨(R Z2695 u84 84),Z6252,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7237,(R u65 Z447 65)⟩,⟨Z1283,Z4634,Z1283,Z1283⟩,⟨Z2096,(R Z5331 u86 86),Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z611 108),Z3996,Z7433,(R u108 Z611 108)⟩,⟨(R Z1389 u95 95),Z4817,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2338,Z5622,Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6755,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u96 Z3299 96) 127),Z7041,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4238 u84 84),(R Z7730 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5035,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2542 49),(R Z6023 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3575,Z7144,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),Z4406,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1930,(R (R Z5202 u84 84) u86 86),Z1930,Z1930⟩,⟨Z2761,Z6320,Z2761,Z2761⟩⟩,⟨⟨Z488,Z3827,Z7271,Z488⟩,⟨Z1300,Z4708,Z1300,Z1300⟩,⟨(R u106 Z2168 106),(R Z5360 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),Z6600,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z658 79),Z4048,(R Z7484 u118 118),(R u79 Z658 79)⟩,⟨(R u96 Z1421 96),Z4877,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2362,Z5795,Z2362,Z2362⟩,⟨(R u127 Z3165 127),Z6778,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z7069,(R u65 Z65 65)⟩,⟨Z889,(R Z4278 u86 86),Z7767,Z889⟩,⟨(R Z1761 u100 100),(R Z5069 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2593 u118 118),Z6153,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3639,Z7176,(R u15 Z308 15)⟩,⟨(R Z1151 u24 24),Z4460,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2015,(R Z5234 u84 84),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6448,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3866,Z7333,(R u15 Z531 15)⟩,⟨Z1323,Z4748,Z1323,Z1323⟩,⟨Z2203,(R Z5413 u86 86),Z2203,Z2203⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u70 Z705 70),Z4088,Z7596,(R u70 Z705 70)⟩,⟨Z1470,(R Z4904 u84 84),Z1470,Z1470⟩,⟨(R u106 Z2386 106),Z5825,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3209,(R Z6816 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7103,(R u65 Z127 65)⟩,⟨Z963,(R Z4311 u86 86),(R Z7852 u118 118),Z963⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5111,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2634 113),Z6196,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3704,Z7215,(R (R Z374 u6 6) u24 24)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4512,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u40 Z2038 40),(R Z5288 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6504,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z586,(R Z3911 u86 86),Z7371,Z586⟩,⟨Z1340,(R Z4781 u84 84),Z1340,Z1340⟩,⟨(R u108 Z2278 108),Z5560,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3093,Z6735,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z735 15),Z4136,(R Z7650 u118 118),(R u15 Z735 15)⟩,⟨(R Z1499 u95 95),(R Z4936 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5864,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3267 63),Z6871,(R u1 Z14 1)⟩,⟨(R u15 Z767 15),(R Z4196 u84 84),Z7702,(R u15 Z767 15)⟩,⟨(R u96 Z1539 96),Z4990,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2529 113),Z5987,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3533,Z7127,(R (R Z193 u84 84) u100 100)⟩,⟨Z1025,Z4368,Z1025,Z1025⟩,⟨Z1911,Z5186,Z1911,Z1911⟩,⟨(R (R Z2699 u84 84) u100 100),Z6272,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z455,Z3764,Z7244,Z455⟩,⟨Z1288,Z4648,Z1288,Z1288⟩,⟨(R Z2108 u42 42),(R Z5336 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,Z6567,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z621 15),Z4014,(R Z7442 u118 118),(R u15 Z621 15)⟩,⟨Z1394,Z4823,Z1394,Z1394⟩,⟨Z2342,Z5647,Z2342,Z2342⟩,⟨Z3124,Z6761,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z7045,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4246 u84 84),Z7735,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5051,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6104,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u70 Z282 70),Z3585,Z7151,(R u70 Z282 70)⟩,⟨Z1083,Z4418,Z1083,Z1083⟩,⟨(R u40 Z1938 40),(R (R Z5206 u84 84) u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2770,Z6340,Z2770,Z2770⟩⟩,⟨⟨Z497,Z3842,Z7289,Z497⟩,⟨Z1304,Z4716,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5387 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3002,Z6620,Z3002,Z3002⟩⟩,⟨⟨Z671,(R Z4056 u84 84),Z7575,Z671⟩,⟨(R u96 Z1427 96),Z4881,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2369 u42 42),Z5806,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3186,Z6784,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,Z7073,(R u65 Z69 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4290 u86 86),(R Z7792 u118 118),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1774 36),(R Z5074 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2597 49),Z6160,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3665,Z7185,(R u15 Z320 15)⟩,⟨(R u88 Z1158 88),Z4480,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R Z5246 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6464,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3875,Z7340,(R u79 Z545 79)⟩,⟨Z1327,(R Z4752 u86 86),Z1327,Z1327⟩,⟨(R Z2214 u44 44),(R Z5417 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6696 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4104,Z7620,(R u70 Z711 70)⟩,⟨Z1480,Z4917,Z1480,Z1480⟩,⟨Z2390,Z5833,Z2390,Z2390⟩,⟨Z3216,Z6820,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z7107,Z139⟩,⟨(R Z967 u84 84),Z4318,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5123,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2652,Z6211,Z2652,Z2652⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3722,Z7223,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1238,Z4600,Z1238,Z1238⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5303 u84 84),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u49 Z2920 49),Z6524,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3970,Z7396,(R u108 Z595 108)⟩,⟨Z1356,(R Z4786 u86 86),Z1356,Z1356⟩,⟨(R u108 Z2287 108),Z5564,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3097 u44 44),Z6739,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),Z4144,(R Z7658 u118 118),(R u15 Z741 15)⟩,⟨Z1507,(R Z4944 u86 86),Z1507,Z1507⟩,⟨(R Z2477 u44 44),Z5869,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),Z6840,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),(R Z6879 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4204 u84 84),Z7711,(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5021,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z5996,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3542,Z7133,(R u1 Z213 1)⟩,⟨Z1032,Z4376,Z1032,Z1032⟩,⟨Z1920,Z5190,Z1920,Z1920⟩,⟨(R u49 Z2712 49),(R Z6288 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z473,Z3773,Z7248,Z473⟩,⟨Z1292,Z4684,Z1292,Z1292⟩,⟨(R u106 Z2115 106),(R Z5344 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2980,Z6580,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z633 15),Z4028,Z7447,(R u15 Z633 15)⟩,⟨Z1402,Z4835,Z1402,Z1402⟩,⟨Z2347,Z5677,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6766,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z7051 u118 118),(R u1 Z38 1)⟩,⟨Z876,(R Z4254 u86 86),Z7745,Z876⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5055,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6124,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u70 Z291 70),Z3595,Z7167,(R u70 Z291 70)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4438,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u70 Z1968 70),(R Z5219 u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2776,Z6412,Z2776,Z2776⟩⟩,⟨⟨(R u106 Z503 106),Z3849,Z7295,(R u106 Z503 106)⟩,⟨Z1308,Z4726,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5394 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3007 106),Z6628,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z690,Z4064,Z7584,Z690⟩,⟨(R u96 Z1439 96),Z4894,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2376,Z5811,Z2376,Z2376⟩,⟨Z3196,Z6790,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7079,(R u1 Z91 1)⟩,⟨Z922,(R Z4298 u86 86),Z7812,Z922⟩,⟨(R Z1812 u100 100),(R Z5083 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2608 49),Z6168,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3689,Z7191,(R u79 Z335 79)⟩,⟨Z1167,Z4492,Z1167,Z1167⟩,⟨Z2029,(R Z5255 u84 84),Z2029,Z2029⟩,⟨Z2855,Z6483,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z556 79),Z3879,Z7350,(R u79 Z556 79)⟩,⟨Z1331,Z4765,Z1331,Z1331⟩,⟨(R u108 Z2224 108),Z5495,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),(R Z6704 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4120,(R Z7632 u118 118),(R u70 Z717 70)⟩,⟨Z1490,(R (R Z4921 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2394,Z5837,Z2394,Z2394⟩,⟨Z3226,Z6826,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3503,Z7112,(R u36 Z157 36)⟩,⟨Z974,Z4334,Z974,Z974⟩,⟨Z1873,Z5160,Z1873,Z1873⟩,⟨(R u36 Z2661 36),Z6224,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7227,(R u1 Z414 1)⟩,⟨Z1247,Z4608,Z1247,Z1247⟩,⟨(R u40 Z2046 40),(R Z5307 u84 84),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z602,Z3980,Z7422,Z602⟩,⟨Z1370,(R Z4794 u86 86),Z1370,Z1370⟩,⟨Z2301,Z5579,Z2301,Z2301⟩,⟨(R u108 Z3105 108),(R Z6746 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z746 79),Z4172,(R Z7676 u118 118),(R u79 Z746 79)⟩,⟨Z1517,(R Z4950 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z5890,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6847,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),(R Z6883 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4224 u84 84),Z7722,(R u79 Z793 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5027,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2537 113),Z6015,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3559,Z7137,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1046,Z4398,Z1046,Z1046⟩,⟨(R u40 Z1925 40),(R (R Z5195 u84 84) u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2743 113),Z6304,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3814,Z7256,(R Z483 u42 42)⟩,⟨Z1296,Z4694,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5350 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2989 u42 42),Z6592,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z647 79),Z4038,Z7457,(R u79 Z647 79)⟩,⟨Z1409,Z4872,Z1409,Z1409⟩,⟨Z2352,Z5791,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6773,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,Z7056,(R u1 Z45 1)⟩,⟨Z885,(R Z4262 u86 86),(R Z7757 u118 118),Z885⟩,⟨(R u36 Z1724 36),(R Z5060 u84 84),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2571 113),Z6132,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3620,Z7171,(R (R u70 Z297 70) u86 86)⟩,⟨Z1142,Z4452,Z1142,Z1142⟩,⟨(R u40 Z1981 40),(R Z5227 u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2806,Z6435,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3861,Z7320,Z512⟩,⟨Z1318,Z4737,Z1318,Z1318⟩,⟨(R u106 Z2181 106),(R Z5408 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3013,Z6664,Z3013,Z3013⟩⟩,⟨⟨(R Z695 u6 6),Z4072,Z7588,(R Z695 u6 6)⟩,⟨Z1456,Z4900,Z1456,Z1456⟩,⟨(R u106 Z2381 106),Z5815,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3200,Z6807,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7096,(R u65 Z116 65)⟩,⟨Z926,(R Z4306 u86 86),(R Z7842 u118 118),Z926⟩,⟨Z1817,(R Z5087 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z6184,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3697,Z7198,(R u79 Z344 79)⟩,⟨(R Z1181 u95 95),Z4502,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u40 Z2034 40),(R Z5282 u84 84),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2873 40),Z6492,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z567,Z3883,Z7359,Z567⟩,⟨Z1336,(R Z4775 u84 84),Z1336,Z1336⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5555,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3071,(R Z6712 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),(R Z4128 u86 86),Z7643,(R u15 Z730 15)⟩,⟨(R Z1494 u95 95),(R Z4932 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6830,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3515,Z7117,(R u36 Z161 36)⟩,⟨Z984,Z4350,Z984,Z984⟩,⟨Z1892,Z5164,Z1892,Z1892⟩,⟨(R u36 Z2667 36),Z6232,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,Z7232,(R u65 Z437 65)⟩,⟨Z1262,Z4617,Z1262,Z1262⟩,⟨(R u40 Z2050 40),(R Z5311 u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3988 u86 86),Z7426,(R u108 Z607 108)⟩,⟨Z1381,(R Z4798 u86 86),Z1381,Z1381⟩,⟨Z2326,Z5583,Z2326,Z2326⟩,⟨Z3110,Z6751,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z751 79),Z4180,(R Z7685 u118 118),(R u79 Z751 79)⟩,⟨Z1525,Z4966,Z1525,Z1525⟩,⟨(R u49 Z2515 49),Z5959,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z6853,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3264,(R Z6861 u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R (R Z4190 u84 84) u86 86),Z7694,(R u15 Z762 15)⟩,⟨Z1533,Z4982,Z1533,Z1533⟩,⟨(R u113 Z2526 113),Z5980,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3527,Z7124,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z995 u24 24),Z4362,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1901,Z5183,Z1901,Z1901⟩,⟨(R (R Z2696 u84 84) u100 100),Z6255,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,Z7238,(R u65 Z449 65)⟩,⟨Z1285,Z4636,Z1285,Z1285⟩,⟨(R Z2104 u42 42),(R Z5332 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z6560,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z612,Z3998,Z7434,Z612⟩,⟨(R Z1390 u95 95),Z4818,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2339,Z5628,Z2339,Z2339⟩,⟨Z3115,Z6756,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u96 Z3300 96) 127),Z7042,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4240 u84 84),Z7731,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5046,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2543 49),(R Z6024 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3577,Z7148,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4408,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1932,(R (R Z5203 u84 84) u86 86),Z1932,Z1932⟩,⟨Z2767,Z6328,Z2767,Z2767⟩⟩,⟨⟨(R u106 Z489 106),Z3828,(R Z7281 u118 118),(R u106 Z489 106)⟩,⟨Z1301,Z4709,Z1301,Z1301⟩,⟨(R u106 Z2170 106),(R Z5382 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2995,Z6608,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z659 79),Z4050,(R Z7486 u118 118),(R u79 Z659 79)⟩,⟨Z1423,Z4878,Z1423,Z1423⟩,⟨Z2363,Z5802,Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z6781,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3432,Z7070,(R u70 (R u65 Z66 65) 70)⟩,⟨Z910,(R Z4280 u86 86),(R Z7768 u118 118),Z910⟩,⟨Z1765,(R Z5070 u84 84),Z1765,Z1765⟩,⟨Z2594,Z6155,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),Z3641,Z7177,(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),Z4466,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5243 u84 84),Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6452,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3868,Z7334,(R u79 Z539 79)⟩,⟨Z1324,Z4749,Z1324,Z1324⟩,⟨Z2204,(R Z5414 u86 86),Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6691,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4092,Z7602,(R u70 Z706 70)⟩,⟨Z1471,(R Z4905 u86 86),Z1471,Z1471⟩,⟨(R u106 Z2387 106),Z5828,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3210,Z6817,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7104,(R u65 Z128 65)⟩,⟨(R Z964 u84 84),(R Z4312 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5113,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2635 113),Z6199,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3706,Z7216,(R u88 (R u70 Z382 70) 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4589,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5289 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2912,Z6512,Z2912,Z2912⟩⟩,⟨⟨(R Z588 u44 44),Z3915,(R Z7375 u118 118),(R Z588 u44 44)⟩,⟨Z1341,(R Z4782 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5561,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3094 u44 44),Z6736,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z736 15),Z4138,Z7651,(R u15 Z736 15)⟩,⟨Z1500,(R Z4938 u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5865,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6837 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z3269 63),(R Z6872 u118 118),(R u1 Z16 1)⟩,⟨(R u79 Z785 79),(R Z4198 u84 84),Z7708,(R u79 Z785 79)⟩,⟨(R u96 Z1542 96),Z4993,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2530 113),Z5991,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3536,Z7128,Z194⟩,⟨Z1026,Z4370,Z1026,Z1026⟩,⟨Z1912,Z5187,Z1912,Z1912⟩,⟨Z2700,Z6280,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3765,Z7245,Z459⟩,⟨Z1289,Z4676,Z1289,Z1289⟩,⟨Z2109,(R Z5337 u86 86),Z2109,Z2109⟩,⟨Z2969,Z6568,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z622 15),Z4016,Z7443,(R u15 Z622 15)⟩,⟨Z1396,Z4824,Z1396,Z1396⟩,⟨Z2343,Z5649,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6762 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,Z7047,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4248 u84 84),Z7738,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3589,Z7159,(R u70 Z284 70)⟩,⟨Z1085,Z4420,Z1085,Z1085⟩,⟨Z1941,(R (R Z5207 u84 84) u86 86),Z1941,Z1941⟩,⟨Z2773,Z6404,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z498 106),Z3845,(R Z7290 u118 118),(R u106 Z498 106)⟩,⟨Z1305,Z4718,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5388 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6623 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z677,(R Z4058 u86 86),(R Z7576 u118 118),Z677⟩,⟨Z1430,Z4882,Z1430,Z1430⟩,⟨(R Z2373 u42 42),Z5807,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3188,Z6785,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7074,(R u65 Z71 65)⟩,⟨(R Z914 u84 84),(R Z4292 u86 86),(R Z7794 u118 118),(R Z914 u84 84)⟩,⟨Z1808,(R Z5079 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z6163 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3666,(R Z7186 u118 118),(R u79 Z328 79)⟩,⟨(R u88 Z1159 88),Z4482,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R Z5250 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6471,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3876,(R Z7341 u118 118),(R u79 Z550 79)⟩,⟨Z1328,Z4759,Z1328,Z1328⟩,⟨(R u108 Z2217 108),Z5427,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z6699,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4108,Z7627,(R u70 Z712 70)⟩,⟨Z1481,Z4918,Z1481,Z1481⟩,⟨(R u106 Z2391 106),Z5834,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3219,Z6821,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7108,Z141⟩,⟨Z969,Z4320,Z969,Z969⟩,⟨(R u36 Z1834 36),Z5129,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2654,Z6212,Z2654,Z2654⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3724,Z7224,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1239,Z4604,Z1239,Z1239⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5304 u84 84),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u49 Z2921 49),(R Z6527 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z599,Z3974,Z7411,Z599⟩,⟨Z1364,(R Z4790 u86 86),Z1364,Z1364⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5565,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3099,Z6740,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z742 79),Z4156,Z7663,(R u79 Z742 79)⟩,⟨Z1508,(R Z4947 u86 86),Z1508,Z1508⟩,⟨(R u108 Z2492 108),Z5870,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3247 63),Z6844,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),Z6880,(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R Z4206 u84 84),Z7719,(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5024,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6000,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3543,Z7134,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1037,Z4386,Z1037,Z1037⟩,⟨Z1922,Z5191,Z1922,Z1922⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z480,Z3774,Z7249,Z480⟩,⟨Z1293,Z4688,Z1293,Z1293⟩,⟨(R u106 Z2116 106),(R Z5346 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),Z6587,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z4032,Z7449,(R u15 Z634 15)⟩,⟨Z1403,Z4840,Z1403,Z1403⟩,⟨Z2348,Z5694,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6767,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,Z7052,(R u1 Z39 1)⟩,⟨Z877,(R Z4256 u86 86),(R Z7746 u118 118),Z877⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6125,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3596,(R Z7168 u118 118),(R (R u70 Z294 70) u86 86)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4440,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5222 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2777,Z6416,Z2777,Z2777⟩⟩,⟨⟨(R u106 Z504 106),Z3854,Z7296,(R u106 Z504 106)⟩,⟨Z1315,Z4728,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5396 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3008 106),Z6659,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z692 u6 6),Z4066,Z7585,(R Z692 u6 6)⟩,⟨(R Z1444 u84 84),Z4897,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2378,Z5812,Z2378,Z2378⟩,⟨Z3197,(R Z6791 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R Z7080 u118 118),(R u1 Z100 1)⟩,⟨Z923,(R Z4300 u86 86),(R Z7815 u118 118),Z923⟩,⟨(R Z1813 u100 100),(R Z5084 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2610 49),Z6172,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3690,Z7192,(R u79 Z340 79)⟩,⟨Z1168,Z4496,Z1168,Z1168⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5277 u84 84),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2859,Z6484,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z557 79),Z3880,(R Z7351 u118 118),(R u79 Z557 79)⟩,⟨Z1332,Z4767,Z1332,Z1332⟩,⟨Z2230,Z5517,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6707,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z720,(R Z4122 u84 84),Z7640,Z720⟩,⟨Z1491,(R Z4923 u84 84),Z1491,Z1491⟩,⟨Z2398,Z5853,Z2398,Z2398⟩,⟨(R Z3227 u118 118),(R Z6827 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z7114,Z158⟩,⟨Z978,Z4336,Z978,Z978⟩,⟨Z1879,Z5161,Z1879,Z1879⟩,⟨(R u36 Z2664 36),(R Z6227 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7228,(R u1 Z415 1)⟩,⟨Z1248,Z4610,Z1248,Z1248⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5308 u84 84),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u113 Z2940 113),Z6536,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z604 108),(R Z3982 u84 84),Z7423,(R u108 Z604 108)⟩,⟨Z1371,(R Z4795 u86 86),Z1371,Z1371⟩,⟨Z2313,Z5580,Z2313,Z2313⟩,⟨Z3106,Z6747,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z747 79),Z4174,Z7682,(R u79 Z747 79)⟩,⟨Z1518,(R Z4951 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z5918,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z6848,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),Z7037,(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4232 u84 84),Z7727,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5028,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2538 113),Z6016,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,Z7139,(R u65 Z232 65)⟩,⟨Z1048,Z4400,Z1048,Z1048⟩,⟨(R u40 Z1926 40),(R (R Z5196 u84 84) u86 86),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2744 113),Z6308,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3817,Z7262,(R Z484 u42 42)⟩,⟨Z1297,Z4696,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5351 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2990 u42 42),(R Z6595 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z648 79),Z4040,Z7458,(R u79 Z648 79)⟩,⟨Z1410,Z4873,Z1410,Z1410⟩,⟨Z2356,Z5792,Z2356,Z2356⟩,⟨(R u127 Z3162 127),Z6775,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3412,Z7057,(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,(R Z4264 u86 86),Z7763,Z886⟩,⟨(R Z1737 u42 42),(R Z5061 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3632,(R Z7172 u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨Z1145,Z4454,Z1145,Z1145⟩,⟨(R u40 Z1983 40),(R Z5231 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2814 63),Z6436,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z513 15),Z3862,Z7321,(R u15 Z513 15)⟩,⟨Z1319,Z4742,Z1319,Z1319⟩,⟨(R u106 Z2182 106),(R Z5409 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,(R Z6667 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z696 u6 6),Z4074,Z7593,(R Z696 u6 6)⟩,⟨Z1464,Z4901,Z1464,Z1464⟩,⟨Z2382,Z5816,Z2382,Z2382⟩,⟨Z3201,Z6808,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7097,(R u65 Z117 65)⟩,⟨Z940,(R Z4308 u86 86),(R Z7849 u118 118),Z940⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5093,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u113 Z2624 113),Z6188,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3699,Z7199,(R u79 Z346 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4506,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5283 u84 84),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R Z2881 u24 24),Z6495,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z568,Z3885,(R Z7360 u118 118),Z568⟩,⟨Z1337,(R Z4776 u84 84),Z1337,Z1337⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5556,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3082,Z6731,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z731 15),Z4130,Z7644,(R u15 Z731 15)⟩,⟨(R Z1495 u95 95),(R Z4933 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5857,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6831,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z172,Z3517,Z7118,Z172⟩,⟨Z985,Z4352,Z985,Z985⟩,⟨Z1894,Z5167,Z1894,Z1894⟩,⟨Z2678,Z6235,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z440 65),Z3747,Z7234,(R u65 Z440 65)⟩,⟨Z1264,Z4620,Z1264,Z1264⟩,⟨(R u40 Z2054 40),(R Z5312 u84 84),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z608,Z3990,Z7430,Z608⟩,⟨Z1382,Z4799,Z1382,Z1382⟩,⟨Z2329,Z5584,Z2329,Z2329⟩,⟨(R u108 Z3111 108),Z6752,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4182,Z7686,(R u79 Z753 79)⟩,⟨(R u96 Z1527 96),Z4970,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2518 49),Z5960,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z6854 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38537 ok38537)
